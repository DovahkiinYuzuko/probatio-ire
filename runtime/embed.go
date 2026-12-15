package runtimeembed

import "embed"

//go:embed rt/types.go rt/jsonraw.go rt/tx.go rt/tagkey.go rt/lock.go rt/lens.go rt/witness_eval.go
var FS embed.FS
