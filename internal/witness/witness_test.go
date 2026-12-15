package witness

import (
	"os"
	"path/filepath"
	"testing"
	"time"
)

func TestWitnessRoundTripTamperExpiryAndConsume(t *testing.T) {
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "flags.json")
	if err := os.WriteFile(cfgPath, []byte(`{"freeze": false, "limit": 50}`), 0644); err != nil {
		t.Fatal(err)
	}
	privFile, pubFile, err := GenerateKeypair()
	if err != nil {
		t.Fatal(err)
	}
	privPath := filepath.Join(dir, "ci.key.json")
	pubPath := filepath.Join(dir, "ci.pub.json")
	if err := SavePrivateKey(privPath, privFile); err != nil {
		t.Fatal(err)
	}
	if err := SavePublicKey(pubPath, pubFile); err != nil {
		t.Fatal(err)
	}
	priv, kid1, err := LoadPrivateKey(privPath)
	if err != nil {
		t.Fatal(err)
	}
	pub, kid2, err := LoadPublicKey(pubPath)
	if err != nil {
		t.Fatal(err)
	}
	if kid1 != kid2 {
		t.Fatalf("key id mismatch: %s vs %s", kid1, kid2)
	}

	now := time.Date(2026, 12, 13, 10, 0, 0, 0, time.UTC)
	ticket, err := MintTicket(priv, MintRequest{
		Tag:       "GateChecked",
		BoundKey:  "target=1.5.0",
		Issuer:    "ci-bot",
		TTL:       time.Hour,
		Now:       now,
		Consumes:  true,
		BaseDir:   dir,
		ReadFiles: map[string]string{"Flags": "flags.json"},
		Reads:     map[string]string{"Flags.freeze": "false", "Flags.limit": "50"},
		Proves:    "Flags.freeze == false && Flags.limit <= 100",
	})
	if err != nil {
		t.Fatalf("MintTicket: %v", err)
	}
	ticketPath := filepath.Join(dir, "gate.witness.json")
	if err := SaveTicket(ticketPath, ticket); err != nil {
		t.Fatal(err)
	}
	loaded, err := LoadTicket(ticketPath)
	if err != nil {
		t.Fatal(err)
	}

	ledger := filepath.Join(dir, "consumed.ledger.json")
	// Check without consuming succeeds.
	res := VerifyTicket(pub, loaded, VerifyOptions{
		BaseDir:    dir,
		Now:        now.Add(10 * time.Minute),
		LedgerPath: ledger,
		ExpectTag:  "GateChecked",
	})
	if !res.OK || res.ConsumedNow || res.FilesChecked != 1 || res.ReadsChecked != 2 || res.ProvesStatus != "true" {
		t.Fatalf("unexpected verify result: %+v", res)
	}

	// Expiry check rejects.
	expRes := VerifyTicket(pub, loaded, VerifyOptions{
		BaseDir: dir,
		Now:     now.Add(2 * time.Hour),
	})
	if expRes.OK {
		t.Fatal("expected expired ticket to fail")
	}

	// Tampered bound key rejects.
	tampered := *loaded
	tampered.BoundKey = "target=9.9.9"
	if VerifyTicket(pub, &tampered, VerifyOptions{BaseDir: dir, Now: now}).OK {
		t.Fatal("expected tampered ticket to fail signature verification")
	}

	// Consume once succeeds, second consume fails.
	c1 := VerifyTicket(pub, loaded, VerifyOptions{
		BaseDir:    dir,
		Now:        now.Add(15 * time.Minute),
		LedgerPath: ledger,
		Consume:    true,
	})
	if !c1.OK || !c1.ConsumedNow {
		t.Fatalf("first consume failed: %+v", c1)
	}
	c2 := VerifyTicket(pub, loaded, VerifyOptions{
		BaseDir:    dir,
		Now:        now.Add(16 * time.Minute),
		LedgerPath: ledger,
		Consume:    true,
	})
	if c2.OK {
		t.Fatal("expected replay consume of single-use ticket to fail")
	}

	// Changing the underlying file invalidates ticket even without ledger.
	if err := os.WriteFile(cfgPath, []byte(`{"freeze": true, "limit": 50}`), 0644); err != nil {
		t.Fatal(err)
	}
	if VerifyTicket(pub, loaded, VerifyOptions{BaseDir: dir, Now: now.Add(5 * time.Minute)}).OK {
		t.Fatal("expected modified bound file to invalidate ticket")
	}
}

func TestWitnessMintRejectsFalseProves(t *testing.T) {
	privFile, _, err := GenerateKeypair()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	privPath := filepath.Join(dir, "k.json")
	_ = SavePrivateKey(privPath, privFile)
	priv, _, err := LoadPrivateKey(privPath)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := MintTicket(priv, MintRequest{
		Tag:    "GateChecked",
		Issuer: "ci",
		Reads:  map[string]string{"Flags.freeze": "true"},
		Proves: "Flags.freeze == false",
	}); err == nil {
		t.Fatal("expected MintTicket to refuse false proves predicate")
	}
}
