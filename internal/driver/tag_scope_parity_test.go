package driver_test

import (
	"os"
	"path/filepath"
	"testing"
)

func TestEvalParityTagScopeCascade(t *testing.T) {
	tmp := t.TempDir()
	flagsPath := filepath.Join(tmp, "flags.json")
	if err := os.WriteFile(flagsPath, []byte(`{"awake": true, "note": "init"}`), 0o600); err != nil {
		t.Fatalf("write flags.json: %v", err)
	}
	src := `
schema Flags @ "flags.json" {
  awake: bool
  note: string
}

tag Awake
tag HasSnack scoped under Awake
tag SnackWarm scoped under HasSnack
tag AuditLogged

flow wake() -> Result<Unit, Error> read Flags.awake produces Awake {
  if !(Flags.awake.get()?) {
    return Err(error("asleep"))
  }
  return Ok(unit())
}

flow wakeFail() -> Result<Unit, Error> read Flags.awake produces Awake {
  return Err(error("nope"))
}

flow grabSnack() requires Awake produces HasSnack {}
flow grabSnackAsync() -> Result<Unit, Error> requires Awake produces HasSnack {
  return Ok(unit())
}
flow warmSnack() requires HasSnack produces SnackWarm {}
flow logAudit() requires Awake produces AuditLogged {}
flow useSnack() requires HasSnack {
  print("snack")
}
flow useAudit() requires AuditLogged {
  print("audit")
}
flow sleep() consumes Awake {}
flow rewakeWithSnack() consumes Awake produces Awake, HasSnack {}

entry flow main() -> Result<Unit, Error>
  read Flags.awake, Flags.note
  write Flags.awake, Flags.note
{
  wake()?
  grabSnack()
  warmSnack()
  logAudit()
  let f = wakeFail()
  match f {
    Ok(_) => {
      return Err(error("unexpected-ok"))
    }
    Err(_) => {
      useSnack()
    }
  }
  let r = wake()
  useSnack()
  let _s = grabSnackAsync()
  r?
  emit Flags.note.set("after-try")
  rewakeWithSnack()
  useSnack()
  sleep()
  useAudit()
  emit Flags.awake.set(false)
  return Ok(unit())
}
`
	irePath := filepath.Join(tmp, "main.ire")
	if err := os.WriteFile(irePath, []byte(src), 0o600); err != nil {
		t.Fatalf("write main.ire: %v", err)
	}
	assertEvalMatchesGo(t, "tag_scope_cascade", tmp, irePath, nil, 0)
}
