package witness

import (
	"crypto/ed25519"
	"encoding/base64"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestP5VerifyTicketFailsClosedOnUnsupportedProves(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "flags.json")
	if err := os.WriteFile(cfgPath, []byte(`{"limit": 50}`), 0644); err != nil {
		t.Fatal(err)
	}
	privFile, pubFile, err := GenerateKeypair()
	if err != nil {
		t.Fatal(err)
	}
	privPath := filepath.Join(dir, "k.key.json")
	pubPath := filepath.Join(dir, "k.pub.json")
	if err := SavePrivateKey(privPath, privFile); err != nil {
		t.Fatal(err)
	}
	if err := SavePublicKey(pubPath, pubFile); err != nil {
		t.Fatal(err)
	}
	priv, _, err := LoadPrivateKey(privPath)
	if err != nil {
		t.Fatal(err)
	}
	pub, _, err := LoadPublicKey(pubPath)
	if err != nil {
		t.Fatal(err)
	}

	now := time.Date(2026, 12, 13, 10, 0, 0, 0, time.UTC)
	unsupportedExpr := "Flags.limit ~ 50"
	ticket, err := MintTicket(priv, MintRequest{
		Tag:       "GateChecked",
		BoundKey:  "k=1",
		Issuer:    "ci",
		TTL:       time.Hour,
		Now:       now,
		BaseDir:   dir,
		ReadFiles: map[string]string{"Flags": "flags.json"},
		Reads:     map[string]string{"Flags.limit": "50"},
		Proves:    unsupportedExpr,
	})
	if err != nil {
		t.Fatalf("MintTicket: %v", err)
	}

	res := VerifyTicket(pub, ticket, VerifyOptions{
		BaseDir:   dir,
		Now:       now.Add(5 * time.Minute),
		ExpectTag: "GateChecked",
	})
	if res.OK {
		t.Fatalf("expected VerifyTicket to fail closed on unsupported proves, got %+v", res)
	}
	if res.ProvesStatus != "unsupported" {
		t.Fatalf("expected ProvesStatus=\"unsupported\", got %q (res=%+v)", res.ProvesStatus, res)
	}
	wantErr := fmt.Sprintf("proves predicate %q uses unsupported expression syntax", unsupportedExpr)
	foundErr := false
	for _, e := range res.Errors {
		if e == wantErr {
			foundErr = true
			break
		}
	}
	if !foundErr {
		t.Fatalf("expected error %q in %v", wantErr, res.Errors)
	}
}

func TestIssue4WitnessSecurityAndLedgerHardening(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "flags.json")
	if err := os.WriteFile(cfgPath, []byte(`{"limit": 50}`), 0o600); err != nil {
		t.Fatal(err)
	}
	privFile, pubFile, err := GenerateKeypair()
	if err != nil {
		t.Fatal(err)
	}
	privPath := filepath.Join(dir, "k.key.json")
	pubPath := filepath.Join(dir, "k.pub.json")
	if err := SavePrivateKey(privPath, privFile); err != nil {
		t.Fatal(err)
	}
	if err := SavePublicKey(pubPath, pubFile); err != nil {
		t.Fatal(err)
	}
	priv, kid, err := LoadPrivateKey(privPath)
	if err != nil {
		t.Fatal(err)
	}
	pub, _, err := LoadPublicKey(pubPath)
	if err != nil {
		t.Fatal(err)
	}
	now := time.Date(2026, 12, 13, 10, 0, 0, 0, time.UTC)

	// 1. MintTicket rejects Reads missing from ReadFiles, and VerifyTicket fails closed if a signed ticket omits ReadFiles.
	if _, err := MintTicket(priv, MintRequest{
		Tag:    "GateChecked",
		Issuer: "ci",
		Reads:  map[string]string{"Flags.limit": "50"},
	}); err == nil {
		t.Fatal("expected MintTicket to reject Reads without ReadFiles")
	}
	unbacked := &Ticket{
		Version:  FormatVersion,
		TicketID: "unbacked-reads-1",
		Tag:      "GateChecked",
		Issuer:   "ci",
		IssuedAt: now.Format(time.RFC3339Nano),
		Reads:    map[string]string{"Flags.limit": "50"},
		KeyID:    kid,
	}
	unbacked.Signature = base64.StdEncoding.EncodeToString(ed25519.Sign(priv, canonicalTranscript(unbacked)))
	if r := VerifyTicket(pub, unbacked, VerifyOptions{BaseDir: dir, Now: now}); r.OK {
		t.Fatalf("expected VerifyTicket to fail closed when Reads schema is missing from ReadFiles, got %+v", r)
	}

	// 2. Consume / ExpectBoundKey enforcement.
	nonConsuming, err := MintTicket(priv, MintRequest{
		Tag:       "GateChecked",
		BoundKey:  "env=prod",
		Issuer:    "ci",
		TTL:       time.Hour,
		Now:       now,
		Consumes:  false,
		BaseDir:   dir,
		ReadFiles: map[string]string{"Flags": "flags.json"},
		Reads:     map[string]string{"Flags.limit": "50"},
	})
	if err != nil {
		t.Fatalf("MintTicket nonConsuming: %v", err)
	}
	ledger := filepath.Join(dir, "ledger.json")
	if r := VerifyTicket(pub, nonConsuming, VerifyOptions{BaseDir: dir, Now: now, ExpectBoundKey: "env=staging"}); r.OK {
		t.Fatal("expected ExpectBoundKey mismatch to fail")
	}
	if r := VerifyTicket(pub, nonConsuming, VerifyOptions{BaseDir: dir, Now: now, ExpectBoundKey: "env=prod"}); !r.OK {
		t.Fatalf("expected ExpectBoundKey match to succeed, got %+v", r)
	}
	if r := VerifyTicket(pub, nonConsuming, VerifyOptions{BaseDir: dir, Now: now, LedgerPath: ledger, Consume: true}); r.OK {
		t.Fatal("expected Consume=true on consumes=false ticket to fail")
	}

	consuming, err := MintTicket(priv, MintRequest{
		Tag:       "GateChecked",
		BoundKey:  "env=prod",
		Issuer:    "ci",
		TTL:       time.Hour,
		Now:       now,
		Consumes:  true,
		BaseDir:   dir,
		ReadFiles: map[string]string{"Flags": "flags.json"},
		Reads:     map[string]string{"Flags.limit": "50"},
	})
	if err != nil {
		t.Fatalf("MintTicket consuming: %v", err)
	}
	if r := VerifyTicket(pub, consuming, VerifyOptions{BaseDir: dir, Now: now}); r.OK {
		t.Fatal("expected single-use ticket without LedgerPath to fail")
	}

	// 3. 32 MiB limit enforced in both MintTicket and VerifyTicket.
	bigRel := "huge.bin"
	bigPath := filepath.Join(dir, bigRel)
	bigFile, err := os.Create(bigPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := bigFile.Truncate(maxWitnessFileBytes + 1); err != nil {
		_ = bigFile.Close()
		t.Fatal(err)
	}
	_ = bigFile.Close()
	if _, err := MintTicket(priv, MintRequest{
		Tag:     "Big",
		Issuer:  "ci",
		BaseDir: dir,
		Files:   []string{bigRel},
	}); err == nil || !strings.Contains(err.Error(), "32 MiB") {
		t.Fatalf("expected 32 MiB error from MintTicket, got: %v", err)
	}
	forgedBig := &Ticket{
		Version:  FormatVersion,
		TicketID: "big-file-1",
		Tag:      "Big",
		Issuer:   "ci",
		IssuedAt: now.Format(time.RFC3339Nano),
		Files:    map[string]string{bigRel: strings.Repeat("0", 64)},
		KeyID:    kid,
	}
	forgedBig.Signature = base64.StdEncoding.EncodeToString(ed25519.Sign(priv, canonicalTranscript(forgedBig)))
	if r := VerifyTicket(pub, forgedBig, VerifyOptions{BaseDir: dir, Now: now}); r.OK || !strings.Contains(strings.Join(r.Errors, ";"), "32 MiB") {
		t.Fatalf("expected VerifyTicket to enforce 32 MiB limit, got %+v", r)
	}

	// 4. Ledger first-creation symlink parent resolution prevents lock split.
	realDir := filepath.Join(dir, "real_ledger_dir")
	if err := os.MkdirAll(realDir, 0o755); err != nil {
		t.Fatal(err)
	}
	symDir := filepath.Join(dir, "sym_ledger_dir")
	if err := os.Symlink(realDir, symDir); err == nil {
		realLedger := filepath.Join(realDir, "first.ledger.json")
		symLedger := filepath.Join(symDir, "first.ledger.json")
		p1, err := resolveLedgerPath(realLedger, true)
		if err != nil {
			t.Fatalf("resolveLedgerPath real: %v", err)
		}
		p2, err := resolveLedgerPath(symLedger, true)
		if err != nil {
			t.Fatalf("resolveLedgerPath sym: %v", err)
		}
		if p1 != p2 {
			t.Fatalf("ledger symlink lock split: real=%q vs sym=%q", p1, p2)
		}
		if r := VerifyTicket(pub, consuming, VerifyOptions{BaseDir: dir, Now: now, LedgerPath: symLedger, Consume: true}); !r.OK {
			t.Fatalf("first consume via symlinked parent failed: %+v", r)
		}
		if r := VerifyTicket(pub, consuming, VerifyOptions{BaseDir: dir, Now: now, LedgerPath: realLedger, Consume: true}); r.OK {
			t.Fatal("expected second consume via real parent to fail as already consumed")
		}
	}
}
