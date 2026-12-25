(() => {
  "use strict";

  const I18N = {
    ja: {
      pageTitle: "Probatio Ire Playground",
      skipToMain: "メインコンテンツへ移動",
      siteLead: "値の範囲・手順の順番・権限の境界を型で守る動作を、ブラウザ上で直接試せます。",
      langToggleLabel: "English",
      langToggleAria: "言語を英語に切り替え",
      loadErrorTitle: "実行モジュールを読み込めませんでした。",
      loadErrorBody: "ローカル環境で開いている場合は、先にビルドスクリプトを実行して HTTP サーバ経由で開いてください。",
      loadErrorHelpSummary: "ローカルでの準備手順",
      tablistLabel: "サンプル選択",
      tabPure: "1. 純粋計算と値の境界",
      tabDungeon: "2. 脱出ゲームの手順と失効",
      tabAgent: "3. AI ツールの段階的公開",
      pureHeading: "ファイルなしの純粋計算と入口の境界チェック",
      pureDesc: "金額（1..1000000）と分割数（1..100）を入力して 1 口あたりの金額を計算します。分割数に 0 や範囲外の値を入れると、計算が走る前に入口で拒否されます。",
      pureAmountLabel: "金額 Amount（1..1000000）",
      pureAmountHint: "許容範囲: 1..1000000 の整数",
      purePartsLabel: "分割数 Parts（1..100）",
      purePartsHint: "許容範囲: 1..100 の整数（0 は拒否）",
      pureBalanceLabel: "元残高 Balance（0..10000000）",
      pureBalanceHint: "残高計算 calcRemaining に使用",
      pureRunBtn: "計算を実行",
      pureZeroBtn: "分割数 0 で拒否を試す",
      pureOverBtn: "金額上限超えを試す",
      resetBtn: "初期値に戻す",
      resultHeading: "実行結果",
      statusWaiting: "準備中",
      statusReady: "準備完了",
      statusUnavailable: "未接続",
      statusOk: "成功",
      statusRejected: "境界で拒否",
      pureSummaryInit: "「計算を実行」または境界テストボタンを押してください。",
      pureTableCaption: "純粋関数の呼び出し結果一覧",
      colCall: "呼び出し",
      colVerdict: "判定",
      colOutput: "戻り値 / 拒否理由",
      notRunYet: "未実行",
      rawOutputSummary: "詳細な応答データを見る",
      rawPlanSummary: "変更計画 JSON 全文を見る",
      dungeonHeading: "脱出ゲームの手順保証と連動失効",
      dungeonDesc: "松明に火をつけて隠し通路を見つけ、鍵を 1 回限り消費して脱出します。松明が消えると隠し通路の発見状態も自動で失効します。下の 3 ファイルを編集して変更計画の作成を試せます。",
      dungeonCaption: "松明（TorchLit）が消えると従属状態（SecretFound）も同時に失効するため、暗闇で鍵を拾う経路は成立しません。",
      dungeonPresetOk: "正常状態（脱出可能）",
      dungeonPresetHp: "HP 0（松明点灯で拒否）",
      dungeonPresetKey: "鍵 0 本（鍵取得で拒否）",
      dungeonRunBtn: "脱出手順を実行",
      dungeonSummaryInit: "プリセットを選ぶかファイルを編集して「脱出手順を実行」を押してください。",
      agentHeading: "保有タグに応じた AI ツールの段階的公開",
      agentDesc: "ダンジョンの鍵と同じ仕組みで、AI エージェントに見せるツールを段階的に制限します。確認段階を切り替えて公開・遮断の変化を確認し、記事データで公開判定を実行できます。",
      agentStageHeading: "1. 確認段階を切り替えて公開ツールを確認",
      agentStageGroupLabel: "保有タグ段階",
      stage0: "初期（タグなし）",
      stage1: "下書き確認済み",
      stage2: "基準通過（100語以上）",
      stage3: "人間承認済み",
      stage4: "公開完了（承認消費後）",
      agentTableCaption: "現在の保有タグにおける各ツールの公開・遮断状態",
      colTool: "ツール名",
      colAccess: "状態",
      colReason: "権限 / 必要な前提",
      agentExecHeading: "2. 記事データで公開ゲートを実行",
      agentPresetOk: "基準通過（640 語・draft）",
      agentPresetShort: "文字数不足（42 語で拒否）",
      agentPresetPub: "公開済み記事（二重公開拒否）",
      agentRunBtn: "公開ゲートを実行",
      agentReviewerLabel: "承認者 ID（2..32 文字の小文字英数字）",
      agentSummaryInit: "記事データを選んで「公開ゲートを実行」を押してください。",
      repoLink: "GitHub リポジトリ",
      svg: {
        dSvgTitle: "脱出ゲームの状態遷移と連動失効の流れ",
        dNode0: "開始",
        dNode1: "松明点灯",
        dNode2: "隠し通路発見",
        dNode3: "鍵を1回消費",
        dNode4: "宝を取得",
        dNode5: "脱出完了",
        dScopeNote: "scoped under TorchLit: 松明消去で自動失効",
      },
      verdictOk: "通過",
      verdictErr: "拒否",
      toolAvailable: "公開中",
      toolBlocked: "遮断",
      invalidIntErr: (field) => `${field}: 整数を入力してください`,
      pureSummaryOk: (share, rem, rec, conserved) =>
        `1 口あたり ${share}、出金後 ${rem}、入金後 ${rec}、保存則=${conserved}（全 4 関数の境界チェックを通過）`,
      pureSummaryErr: (msg) => `入口の型制約で拒否されました: ${msg}`,
      dungeonSummaryOk: (ops, stdout) => `変更計画を生成しました（変更操作 ${ops} 件 / 出力: ${stdout}）`,
      dungeonSummaryErr: (msg) => `条件を満たさないため変更計画は生成されませんでした: ${msg}`,
      agentSummaryOk: (ops, stdout) => `公開計画を生成しました（変更操作 ${ops} 件 / 出力: ${stdout}）`,
      agentSummaryErr: (msg) => `公開ゲートで拒否されました: ${msg}`,
      stageNotes: [
        "保有タグなし: 読み取り専用の inspectDraft のみ公開され、書き込み系ツールは一覧から除外されます。",
        "保有タグ [DraftInspected]: 下書き確認後、文字数基準を調べる checkEditorialPolicy が解放されます。",
        "保有タグ [DraftInspected, PolicyPassed]: 100 語以上の基準を通過し、人間承認を受け取る acceptHumanApproval が解放されます。",
        "保有タグ [DraftInspected, PolicyPassed, HumanApproved]: 全前提が揃い、publishArticle が 1 回だけ実行可能になります。",
        "保有タグ [Published]: publishArticle 実行時に前提 3 タグが消費されたため、二重公開ツールは再び遮断されます。",
      ],
      toolMeta: {
        inspectDraft: "読み取り専用（Article.id, Article.status） -> DraftInspected 発行",
        checkEditorialPolicy: "読み取り専用（Article.word_count >= 100） -> PolicyPassed 発行",
        acceptHumanApproval: "前提確認後に人間承認を登録 -> HumanApproved 発行",
        publishArticle: "3 タグを 1 回限り消費し PublishEnv / Article へ書き込み -> Published 発行",
      },
      missingPrefix: "不足タグ: ",
    },
    en: {
      pageTitle: "Probatio Ire Playground",
      skipToMain: "Skip to main content",
      siteLead: "Try value range checks, ordered step dependencies, and capability gates directly in your browser.",
      langToggleLabel: "日本語",
      langToggleAria: "Switch language to Japanese",
      loadErrorTitle: "Could not load execution modules.",
      loadErrorBody: "If you opened this locally, run the build script first and serve the playground directory over HTTP.",
      loadErrorHelpSummary: "Local setup commands",
      tablistLabel: "Choose an example",
      tabPure: "1. Pure Core & Value Bounds",
      tabDungeon: "2. Dungeon Flow & Scoped Revocation",
      tabAgent: "3. Staged AI Tool Exposure",
      pureHeading: "File-Free Pure Calculation & Entry Boundary Checks",
      pureDesc: "Enter an amount (1..1000000) and parts (1..100) to compute each share. Passing 0 or an out-of-range value is rejected at the entry boundary before calculation runs.",
      pureAmountLabel: "Amount (1..1000000)",
      pureAmountHint: "Allowed range: integer in 1..1000000",
      purePartsLabel: "Parts (1..100)",
      purePartsHint: "Allowed range: integer in 1..100 (0 is rejected)",
      pureBalanceLabel: "Initial Balance (0..10000000)",
      pureBalanceHint: "Used by calcRemaining",
      pureRunBtn: "Run Calculation",
      pureZeroBtn: "Test parts = 0 rejection",
      pureOverBtn: "Test amount overflow",
      resetBtn: "Reset defaults",
      resultHeading: "Result",
      statusWaiting: "Loading",
      statusReady: "Ready",
      statusUnavailable: "Unavailable",
      statusOk: "Passed",
      statusRejected: "Rejected",
      pureSummaryInit: "Click \"Run Calculation\" or one of the boundary buttons.",
      pureTableCaption: "Pure function call results",
      colCall: "Call",
      colVerdict: "Status",
      colOutput: "Return value / Rejection reason",
      notRunYet: "Not run yet",
      rawOutputSummary: "Inspect raw response data",
      rawPlanSummary: "Inspect full change plan JSON",
      dungeonHeading: "Ordered Dungeon Escape & Linked Revocation",
      dungeonDesc: "Light the torch, find the secret wall, consume the brass key once, and escape. Extinguishing the torch automatically revokes SecretFound. Edit the three files below to stage a change plan.",
      dungeonCaption: "When TorchLit is consumed, its dependent tag SecretFound is revoked automatically, preventing key pickup in the dark.",
      dungeonPresetOk: "Valid state (escapable)",
      dungeonPresetHp: "HP 0 (blocked at torch)",
      dungeonPresetKey: "0 keys (blocked at pickup)",
      dungeonRunBtn: "Run Escape Plan",
      dungeonSummaryInit: "Pick a preset or edit the files, then click \"Run Escape Plan\".",
      agentHeading: "Tag-Gated AI Tool Exposure",
      agentDesc: "Using the exact same tag mechanism as the dungeon key, tools exposed to an AI agent unlock step by step. Switch stages to inspect allowed vs. blocked tools, then run the publish gate against article data.",
      agentStageHeading: "1. Switch held-tag stage to inspect exposed tools",
      agentStageGroupLabel: "Held tag stages",
      stage0: "Initial (no tags)",
      stage1: "Draft inspected",
      stage2: "Policy passed (>= 100 words)",
      stage3: "Human approved",
      stage4: "Published (approval consumed)",
      agentTableCaption: "Tool exposure status for the selected held-tag stage",
      colTool: "Tool",
      colAccess: "Status",
      colReason: "Capability / Missing prerequisite",
      agentExecHeading: "2. Run the publish gate on article files",
      agentPresetOk: "Passes policy (640 words, draft)",
      agentPresetShort: "Too short (42 words, rejected)",
      agentPresetPub: "Already published (rejected)",
      agentRunBtn: "Run Publish Gate",
      agentReviewerLabel: "Reviewer ID (2..32 lowercase chars)",
      agentSummaryInit: "Choose an article preset and click \"Run Publish Gate\".",
      repoLink: "GitHub Repository",
      svg: {
        dSvgTitle: "Dungeon escape state transition and linked revocation flow",
        dNode0: "Start",
        dNode1: "Light torch",
        dNode2: "Find secret",
        dNode3: "Consume key",
        dNode4: "Take gold",
        dNode5: "Escaped",
        dScopeNote: "scoped under TorchLit: revoked when torch goes out",
      },
      verdictOk: "OK",
      verdictErr: "Blocked",
      toolAvailable: "Exposed",
      toolBlocked: "Blocked",
      invalidIntErr: (field) => `${field}: enter a valid integer`,
      pureSummaryOk: (share, rem, rec, conserved) =>
        `Per share: ${share}, remaining: ${rem}, received: ${rec}, conserved=${conserved} (all 4 functions passed)`,
      pureSummaryErr: (msg) => `Rejected at entry boundary: ${msg}`,
      dungeonSummaryOk: (ops, stdout) => `Change plan staged (${ops} ops / output: ${stdout})`,
      dungeonSummaryErr: (msg) => `Plan rejected because a precondition failed: ${msg}`,
      agentSummaryOk: (ops, stdout) => `Publish plan staged (${ops} ops / output: ${stdout})`,
      agentSummaryErr: (msg) => `Blocked by publish gate: ${msg}`,
      stageNotes: [
        "Held tags []: only read-only inspectDraft is exposed; write tools stay hidden.",
        "Held tags [DraftInspected]: checkEditorialPolicy unlocks to verify the 100-word requirement.",
        "Held tags [DraftInspected, PolicyPassed]: acceptHumanApproval unlocks after editorial verification.",
        "Held tags [DraftInspected, PolicyPassed, HumanApproved]: all prerequisites hold; publishArticle unlocks for a single use.",
        "Held tags [Published]: all 3 prerequisite tags were consumed on publish, so publishArticle is blocked again.",
      ],
      toolMeta: {
        inspectDraft: "Read-only (Article.id, Article.status) -> produces DraftInspected",
        checkEditorialPolicy: "Read-only (Article.word_count >= 100) -> produces PolicyPassed",
        acceptHumanApproval: "Records reviewer approval -> produces HumanApproved",
        publishArticle: "Consumes all 3 tags once and writes PublishEnv / Article -> produces Published",
      },
      missingPrefix: "Missing tags: ",
    },
  };

  // Tool prerequisite graph matching examples/agent_gate/main.ire
  const AGENT_TOOL_RULES = [
    { name: "inspectDraft", requires: [] },
    { name: "checkEditorialPolicy", requires: ["DraftInspected"] },
    { name: "acceptHumanApproval", requires: ["DraftInspected", "PolicyPassed"] },
    { name: "publishArticle", requires: ["DraftInspected", "PolicyPassed", "HumanApproved"] },
  ];

  const AGENT_STAGE_TAGS = [
    [],
    ["DraftInspected"],
    ["DraftInspected", "PolicyPassed"],
    ["DraftInspected", "PolicyPassed", "HumanApproved"],
    ["Published"],
  ];

  const DUNGEON_PRESETS = {
    ok: {
      hero: `# Adventure status (comments and unmanaged keys remain intact)
name = "yuzuko" # preserved

[status]
hp = 100
room = "entrance"
torch_lit = false
has_treasure = false

[notes]
memo = "light torch before inspecting secret wall"
lucky_number = 777
`,
      dungeon: `# Dungeon state (YAML comments remain intact)
chamber:
  door_locked: true
  secret_open: false
  escaped: false

lore:
  title: "The Sealed Vault"
  floor: 1
`,
      bag: `{
  "brass_key": 1,
  "gold_coins": 0,
  "relic_seed": 9007199254740995
}
`,
    },
    hp0: {
      hero: `name = "yuzuko"

[status]
hp = 0
room = "entrance"
torch_lit = false
has_treasure = false
`,
      dungeon: `chamber:
  door_locked: true
  secret_open: false
  escaped: false
`,
      bag: `{
  "brass_key": 1,
  "gold_coins": 0
}
`,
    },
    noKey: {
      hero: `name = "yuzuko"

[status]
hp = 100
room = "entrance"
torch_lit = false
has_treasure = false
`,
      dungeon: `chamber:
  door_locked: true
  secret_open: false
  escaped: false
`,
      bag: `{
  "brass_key": 0,
  "gold_coins": 0
}
`,
    },
  };

  const AGENT_PRESETS = {
    ok: {
      article: `{
  "id": "art-104",
  "title": "Why Type-Safe IO Prevents Agent Drift",
  "status": "draft",
  "word_count": 640,
  "approved_by": "pending"
}
`,
      env: `# Publish pipeline config (comments and unmanaged lines remain intact)
PUBLISH_STATE=draft
LAST_ARTICLE_ID=art-000
PUBLISHED_BY=none

EDITORIAL_REGION=ap-northeast-1
`,
    },
    short: {
      article: `{
  "id": "art-104",
  "title": "Too Short Draft",
  "status": "draft",
  "word_count": 42,
  "approved_by": "pending"
}
`,
      env: `PUBLISH_STATE=draft
LAST_ARTICLE_ID=art-000
PUBLISHED_BY=none
`,
    },
    published: {
      article: `{
  "id": "art-104",
  "title": "Already Published",
  "status": "published",
  "word_count": 640,
  "approved_by": "yuzuko"
}
`,
      env: `PUBLISH_STATE=published
LAST_ARTICLE_ID=art-104
PUBLISHED_BY=yuzuko
`,
    },
  };

  const state = {
    lang: "ja",
    stageIndex: 0,
    modules: {
      ledger: null,
      dungeon: null,
      agent: null,
    },
    moduleStatus: {
      ledger: "loading",
      dungeon: "loading",
      agent: "loading",
    },
    lastPure: null,
    lastDungeon: null,
    lastAgent: null,
  };

  function detectInitialLang() {
    const params = new URLSearchParams(window.location.search);
    const q = (params.get("lang") || "").toLowerCase();
    if (q === "en" || q === "ja") return q;
    return "ja";
  }

  function t() {
    return I18N[state.lang];
  }

  function setStatus(el, kind, text) {
    el.textContent = text;
    el.dataset.state = kind;
  }

  function syncIdleModuleStatus(moduleKey, statusId) {
    const dict = t();
    const el = document.getElementById(statusId);
    const st = state.moduleStatus[moduleKey];
    if (st === "ready") setStatus(el, "ready", dict.statusReady);
    else if (st === "unavailable") setStatus(el, "idle", dict.statusUnavailable);
    else setStatus(el, "idle", dict.statusWaiting);
  }

  function applyLanguage(lang, isInitialBoot) {
    const langChanged = lang !== state.lang;
    state.lang = lang;
    const dict = t();
    document.documentElement.lang = lang;
    document.title = dict.pageTitle;

    if (!isInitialBoot || langChanged || lang !== "ja") {
      document.querySelectorAll("[data-i18n]").forEach((el) => {
        const key = el.getAttribute("data-i18n");
        if (key && typeof dict[key] === "string") {
          el.textContent = dict[key];
        }
      });

      document.querySelectorAll("[data-i18n-aria-label]").forEach((el) => {
        const key = el.getAttribute("data-i18n-aria-label");
        if (key && typeof dict[key] === "string") {
          el.setAttribute("aria-label", dict[key]);
        }
      });

      document.querySelectorAll("[data-svg-i18n]").forEach((el) => {
        const key = el.getAttribute("data-svg-i18n");
        if (key && dict.svg && dict.svg[key]) {
          el.textContent = dict.svg[key];
        }
      });
    }

    const toggleBtn = document.getElementById("lang-toggle");
    const toggleLabel = document.getElementById("lang-toggle-label");
    toggleLabel.textContent = dict.langToggleLabel;
    toggleBtn.setAttribute("aria-label", dict.langToggleAria);

    renderAgentStage(state.stageIndex);

    if (state.lastPure) renderPureOutput(state.lastPure);
    else syncIdleModuleStatus("ledger", "pure-status");

    if (state.lastDungeon) renderDungeonOutput(state.lastDungeon);
    else syncIdleModuleStatus("dungeon", "dungeon-status");

    if (state.lastAgent) renderAgentOutput(state.lastAgent);
    else syncIdleModuleStatus("agent", "agent-status");
  }

  function initTabs() {
    const tabs = Array.from(document.querySelectorAll('[role="tab"]'));
    const panels = {
      pure: document.getElementById("panel-pure"),
      dungeon: document.getElementById("panel-dungeon"),
      agent: document.getElementById("panel-agent"),
    };

    function activate(tab, moveFocus) {
      const key = tab.getAttribute("data-tab");
      tabs.forEach((btn) => {
        const selected = btn === tab;
        btn.setAttribute("aria-selected", selected ? "true" : "false");
        btn.tabIndex = selected ? 0 : -1;
      });
      Object.entries(panels).forEach(([pKey, panel]) => {
        panel.hidden = pKey !== key;
      });
      if (moveFocus) tab.focus();
    }

    tabs.forEach((tab, idx) => {
      tab.tabIndex = idx === 0 ? 0 : -1;
      tab.addEventListener("click", () => activate(tab, false));
      tab.addEventListener("keydown", (e) => {
        let next = -1;
        if (e.key === "ArrowRight") next = (idx + 1) % tabs.length;
        else if (e.key === "ArrowLeft") next = (idx - 1 + tabs.length) % tabs.length;
        else if (e.key === "Home") next = 0;
        else if (e.key === "End") next = tabs.length - 1;
        if (next >= 0) {
          e.preventDefault();
          activate(tabs[next], true);
        }
      });
    });
  }

  async function loadWasmModule(wasmUrl, namespace) {
    if (typeof window.Go !== "function") {
      throw new Error("wasm_exec.js is not loaded");
    }
    const go = new window.Go();
    const resp = await fetch(wasmUrl);
    if (!resp.ok) {
      throw new Error(`failed to fetch ${wasmUrl} (${resp.status})`);
    }
    const bytes = await resp.arrayBuffer();
    const { instance } = await WebAssembly.instantiate(bytes, go.importObject);
    let runErr = null;
    Promise.resolve(go.run(instance)).catch((err) => {
      runErr = err || new Error(`WASM runtime exited for ${namespace}`);
    });
    for (let i = 0; i < 150 && !globalThis[namespace]; i += 1) {
      if (runErr) throw runErr;
      await new Promise((r) => setTimeout(r, 20));
    }
    if (runErr) throw runErr;
    if (!globalThis[namespace]) {
      throw new Error(`namespace ${namespace} did not initialize`);
    }
    return globalThis[namespace];
  }

  function parseStrictInt(rawValue, fieldName) {
    const trimmed = String(rawValue ?? "").trim();
    if (!/^-?\d+$/.test(trimmed)) {
      return { ok: false, raw: trimmed, error: t().invalidIntErr(fieldName) };
    }
    const num = Number(trimmed);
    if (!Number.isSafeInteger(num)) {
      return { ok: false, raw: trimmed, error: t().invalidIntErr(fieldName) };
    }
    return { ok: true, value: num, raw: trimmed };
  }

  function renderPureOutput(payload) {
    const dict = t();
    const statusEl = document.getElementById("pure-status");
    const summaryEl = document.getElementById("pure-summary");
    const tbody = document.getElementById("pure-table-body");
    const rawEl = document.getElementById("pure-raw");

    tbody.textContent = "";
    const rows = [
      { call: `calcPerShare(${payload.amountLabel}, ${payload.partsLabel})`, res: payload.shareRes },
      { call: `calcRemaining(${payload.balanceLabel}, ${payload.amountLabel})`, res: payload.remRes },
      { call: `calcReceived(25000, ${payload.amountLabel})`, res: payload.recRes },
      { call: payload.consCall, res: payload.consRes },
    ];

    let firstErr = null;
    for (const row of rows) {
      const tr = document.createElement("tr");
      const tdCall = document.createElement("td");
      const code = document.createElement("code");
      code.textContent = row.call;
      tdCall.appendChild(code);

      const tdVerdict = document.createElement("td");
      tdVerdict.textContent = row.res.ok ? dict.verdictOk : dict.verdictErr;
      tdVerdict.className = row.res.ok ? "pg-cell-ok" : "pg-cell-err";

      const tdOut = document.createElement("td");
      tdOut.textContent = row.res.ok ? String(row.res.value) : String(row.res.error || "error");
      if (!row.res.ok && !firstErr) firstErr = row.res.error || "constraint error";

      tr.append(tdCall, tdVerdict, tdOut);
      tbody.appendChild(tr);
    }

    if (firstErr) {
      setStatus(statusEl, "err", dict.statusRejected);
      summaryEl.textContent = dict.pureSummaryErr(firstErr);
    } else {
      setStatus(statusEl, "ok", dict.statusOk);
      summaryEl.textContent = dict.pureSummaryOk(
        payload.shareRes.value,
        payload.remRes.value,
        payload.recRes.value,
        payload.consRes.value
      );
    }

    rawEl.textContent = JSON.stringify(payload, null, 2);
  }

  function runPure() {
    if (!state.modules.ledger) return;
    const pAmount = parseStrictInt(document.getElementById("pure-amount").value, "amount");
    const pParts = parseStrictInt(document.getElementById("pure-parts").value, "parts");
    const pBalance = parseStrictInt(document.getElementById("pure-balance").value, "balance");

    const amountLabel = pAmount.raw === "" ? '""' : pAmount.raw;
    const partsLabel = pParts.raw === "" ? '""' : pParts.raw;
    const balanceLabel = pBalance.raw === "" ? '""' : pBalance.raw;

    const shareRes = (!pAmount.ok || !pParts.ok)
      ? { ok: false, error: !pAmount.ok ? pAmount.error : pParts.error }
      : state.modules.ledger.calcPerShare(pAmount.value, pParts.value);

    const remRes = (!pBalance.ok || !pAmount.ok)
      ? { ok: false, error: !pBalance.ok ? pBalance.error : pAmount.error }
      : state.modules.ledger.calcRemaining(pBalance.value, pAmount.value);

    const recRes = !pAmount.ok
      ? { ok: false, error: pAmount.error }
      : state.modules.ledger.calcReceived(25000, pAmount.value);

    let consCall = `checkConservation(${balanceLabel}, 25000, ?, ?)`;
    let consRes;
    if (!pBalance.ok || !remRes.ok || !recRes.ok) {
      consRes = {
        ok: false,
        error: !pBalance.ok ? pBalance.error : (!remRes.ok ? remRes.error : recRes.error),
      };
    } else {
      consCall = `checkConservation(${pBalance.value}, 25000, ${remRes.value}, ${recRes.value})`;
      consRes = state.modules.ledger.checkConservation(pBalance.value, 25000, remRes.value, recRes.value);
    }

    state.lastPure = {
      amountLabel,
      partsLabel,
      balanceLabel,
      shareRes,
      remRes,
      recRes,
      consCall,
      consRes,
    };
    renderPureOutput(state.lastPure);
  }

  function renderPlanOutput(prefix, fmtOk, fmtErr, res) {
    const dict = t();
    const statusEl = document.getElementById(`${prefix}-status`);
    const summaryEl = document.getElementById(`${prefix}-summary`);
    const rawEl = document.getElementById(`${prefix}-raw`);

    if (res.ok) {
      const ops = Array.isArray(res.plan && res.plan.plan)
        ? res.plan.plan.length
        : (typeof (res.plan && res.plan.count) === "number" ? res.plan.count : 0);
      const out = String(res.stdout || "").trim();
      setStatus(statusEl, "ok", dict.statusOk);
      summaryEl.textContent = fmtOk(ops, out);
    } else {
      setStatus(statusEl, "err", dict.statusRejected);
      summaryEl.textContent = fmtErr(res.error || "rejected");
    }
    rawEl.textContent = JSON.stringify(res, null, 2);
  }

  function setDungeonPreset(key) {
    const preset = DUNGEON_PRESETS[key];
    document.getElementById("dungeon-hero").value = preset.hero;
    document.getElementById("dungeon-yaml").value = preset.dungeon;
    document.getElementById("dungeon-bag").value = preset.bag;
  }

  function renderDungeonOutput(res) {
    const dict = t();
    renderPlanOutput("dungeon", dict.dungeonSummaryOk, dict.dungeonSummaryErr, res);
  }

  function runDungeon() {
    if (!state.modules.dungeon) return;
    const res = state.modules.dungeon.run({
      files: {
        "hero.toml": document.getElementById("dungeon-hero").value,
        "dungeon.yaml": document.getElementById("dungeon-yaml").value,
        "bag.json": document.getElementById("dungeon-bag").value,
      },
      traceEnabled: true,
    });
    state.lastDungeon = res;
    renderDungeonOutput(res);
  }

  function renderAgentStage(index) {
    state.stageIndex = index;
    const dict = t();
    const heldSet = new Set(AGENT_STAGE_TAGS[index] || []);

    document.querySelectorAll(".pg-stage-btn").forEach((btn) => {
      const active = Number(btn.getAttribute("data-stage")) === index;
      btn.setAttribute("aria-pressed", active ? "true" : "false");
    });

    document.getElementById("agent-stage-note").textContent = dict.stageNotes[index] || "";

    const tbody = document.getElementById("agent-tools-body");
    tbody.textContent = "";

    const available = [];
    const blocked = [];
    for (const rule of AGENT_TOOL_RULES) {
      const missing = rule.requires.filter((tag) => !heldSet.has(tag));
      if (missing.length === 0) available.push(rule.name);
      else blocked.push({ name: rule.name, missing });
    }

    for (const name of available) {
      const tr = document.createElement("tr");
      const tdName = document.createElement("td");
      const code = document.createElement("code");
      code.textContent = name;
      tdName.appendChild(code);

      const tdState = document.createElement("td");
      tdState.textContent = dict.toolAvailable;
      tdState.className = "pg-cell-ok";

      const tdReason = document.createElement("td");
      tdReason.textContent = dict.toolMeta[name] || "";

      tr.append(tdName, tdState, tdReason);
      tbody.appendChild(tr);
    }

    for (const item of blocked) {
      const tr = document.createElement("tr");
      const tdName = document.createElement("td");
      const code = document.createElement("code");
      code.textContent = item.name;
      tdName.appendChild(code);

      const tdState = document.createElement("td");
      tdState.textContent = dict.toolBlocked;
      tdState.className = "pg-cell-err";

      const tdReason = document.createElement("td");
      tdReason.textContent = `${dict.missingPrefix}${item.missing.join(", ")}`;

      tr.append(tdName, tdState, tdReason);
      tbody.appendChild(tr);
    }
  }

  function setAgentPreset(key) {
    const preset = AGENT_PRESETS[key];
    document.getElementById("agent-article").value = preset.article;
    document.getElementById("agent-env").value = preset.env;
  }

  function renderAgentOutput(res) {
    const dict = t();
    renderPlanOutput("agent", dict.agentSummaryOk, dict.agentSummaryErr, res);
  }

  function runAgent() {
    if (!state.modules.agent) return;
    const reviewer = document.getElementById("agent-reviewer").value;
    const res = state.modules.agent.run({
      args: [reviewer],
      files: {
        "article.json": document.getElementById("agent-article").value,
        "publish.env": document.getElementById("agent-env").value,
      },
      traceEnabled: true,
    });
    state.lastAgent = res;
    renderAgentOutput(res);
  }

  function bindPrintDetailsExpansion() {
    const openedForPrint = [];
    window.addEventListener("beforeprint", () => {
      openedForPrint.length = 0;
      document.querySelectorAll("details:not([open])").forEach((d) => {
        d.open = true;
        openedForPrint.push(d);
      });
    });
    window.addEventListener("afterprint", () => {
      while (openedForPrint.length > 0) {
        openedForPrint.pop().open = false;
      }
    });
  }

  function bindEvents() {
    document.getElementById("lang-toggle").addEventListener("click", () => {
      applyLanguage(state.lang === "ja" ? "en" : "ja", false);
    });

    document.getElementById("pure-form").addEventListener("submit", (e) => {
      e.preventDefault();
      runPure();
    });
    document.getElementById("btn-pure-zero").addEventListener("click", () => {
      document.getElementById("pure-parts").value = "0";
      runPure();
    });
    document.getElementById("btn-pure-over").addEventListener("click", () => {
      document.getElementById("pure-amount").value = "1000001";
      runPure();
    });
    document.getElementById("btn-pure-reset").addEventListener("click", () => {
      document.getElementById("pure-amount").value = "15000";
      document.getElementById("pure-parts").value = "4";
      document.getElementById("pure-balance").value = "50000";
      if (state.modules.ledger) runPure();
    });

    document.getElementById("btn-dungeon-preset-ok").addEventListener("click", () => {
      setDungeonPreset("ok");
      if (state.modules.dungeon) runDungeon();
    });
    document.getElementById("btn-dungeon-preset-hp").addEventListener("click", () => {
      setDungeonPreset("hp0");
      if (state.modules.dungeon) runDungeon();
    });
    document.getElementById("btn-dungeon-preset-key").addEventListener("click", () => {
      setDungeonPreset("noKey");
      if (state.modules.dungeon) runDungeon();
    });
    document.getElementById("btn-dungeon-run").addEventListener("click", runDungeon);

    document.querySelectorAll(".pg-stage-btn").forEach((btn) => {
      btn.addEventListener("click", () => {
        renderAgentStage(Number(btn.getAttribute("data-stage")));
      });
    });

    document.getElementById("btn-agent-preset-ok").addEventListener("click", () => {
      setAgentPreset("ok");
      if (state.modules.agent) runAgent();
    });
    document.getElementById("btn-agent-preset-short").addEventListener("click", () => {
      setAgentPreset("short");
      if (state.modules.agent) runAgent();
    });
    document.getElementById("btn-agent-preset-pub").addEventListener("click", () => {
      setAgentPreset("published");
      if (state.modules.agent) runAgent();
    });
    document.getElementById("btn-agent-run").addEventListener("click", runAgent);

    bindPrintDetailsExpansion();
  }

  async function bootWasm() {
    const loadAlert = document.getElementById("load-alert");
    let anyFailed = false;

    const specs = [
      { key: "ledger", url: "./wasm/pure_ledger.wasm", ns: "ProbatioLedger", statusId: "pure-status", btns: ["btn-pure-run", "btn-pure-zero", "btn-pure-over"] },
      { key: "dungeon", url: "./wasm/dungeon_escape.wasm", ns: "ProbatioDungeon", statusId: "dungeon-status", btns: ["btn-dungeon-run"] },
      { key: "agent", url: "./wasm/agent_gate.wasm", ns: "ProbatioAgentGate", statusId: "agent-status", btns: ["btn-agent-run"] },
    ];

    await Promise.all(
      specs.map(async (s) => {
        try {
          const api = await loadWasmModule(s.url, s.ns);
          state.modules[s.key] = api;
          state.moduleStatus[s.key] = "ready";
          s.btns.forEach((id) => {
            const el = document.getElementById(id);
            if (el) el.disabled = false;
          });
          setStatus(document.getElementById(s.statusId), "ready", t().statusReady);
        } catch (err) {
          anyFailed = true;
          state.moduleStatus[s.key] = "unavailable";
          console.error(`[playground] failed to load ${s.ns}:`, err);
          setStatus(document.getElementById(s.statusId), "idle", t().statusUnavailable);
        }
      })
    );

    if (anyFailed) {
      loadAlert.hidden = false;
    }
  }

  document.addEventListener("DOMContentLoaded", () => {
    setDungeonPreset("ok");
    setAgentPreset("ok");
    initTabs();
    bindEvents();
    applyLanguage(detectInitialLang(), true);
    bootWasm();
  });
})();
