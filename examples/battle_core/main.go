package main

import (
	"encoding/json"
	"fmt"
	"os"
	"strings"

	"example.com/battlecore"
)

func main() {
	// 1. Normal combat calculation through the generated Go package
	dmg, err := battlecore.CalcDamage(180, 40, 1)
	if err != nil {
		fmt.Fprintf(os.Stderr, "unexpected damage error: %v\n", err)
		os.Exit(1)
	}
	left, err := battlecore.RemainingHp(300, dmg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "unexpected remaining hp error: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("normal hit: damage=%d boss_hp_after=%d\n", dmg, left)

	// 2. Out-of-range cheat values and zero divisor are blocked at the boundary
	if _, err := battlecore.CalcDamage(99999, 40, 1); err != nil {
		fmt.Printf("cheat atk(99999) rejected: %v\n", err)
	}
	if _, err := battlecore.CalcDamage(180, 40, 0); err != nil {
		fmt.Printf("zero critDiv(0) rejected: %v\n", err)
	}

	// 3. In-memory save file update plan (save.json on disk stays untouched)
	saveBytes, err := os.ReadFile("save.json")
	if err != nil {
		fmt.Fprintf(os.Stderr, "read save.json: %v\n", err)
		os.Exit(1)
	}
	res, err := battlecore.Run(battlecore.RunOptions{
		Files: map[string][]byte{"save.json": saveBytes},
	})
	if err != nil {
		fmt.Fprintf(os.Stderr, "battlecore.Run failed: %v\n", err)
		os.Exit(1)
	}
	var plan struct {
		Count int `json:"count"`
		Plan  []struct {
			Key string `json:"key"`
			Old string `json:"old"`
			New string `json:"new"`
		} `json:"plan"`
	}
	if err := json.Unmarshal(res.PlanJSON, &plan); err != nil {
		fmt.Fprintf(os.Stderr, "parse plan JSON: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("flow stdout: %s\n", strings.TrimSpace(res.Stdout))
	fmt.Printf("staged save changes (%d ops, save.json untouched):\n", plan.Count)
	for _, op := range plan.Plan {
		fmt.Printf("  - %s: %s -> %s\n", op.Key, op.Old, op.New)
	}
}
