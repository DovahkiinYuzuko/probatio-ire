package runtimeembed

import "embed"

//go:embed rt/types.go rt/jsonraw.go rt/jsonraw_decode.go rt/plan_types.go rt/fs_safe.go rt/tag_scope.go rt/tx.go rt/tx_commit.go rt/tx_memory.go rt/tagkey.go rt/lock.go rt/lens.go rt/lens_span.go rt/lens_env.go rt/lens_toml.go rt/lens_yaml.go rt/witness_lex.go rt/witness_eval.go rt/witness_ops.go
var FS embed.FS
