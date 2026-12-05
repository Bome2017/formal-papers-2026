module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Ron-Zewi, Mor Weiss, "Zero-knowledge
   and Quantum CSS Codes Are Equivalent", arXiv:2603.08941 (v2),
   https://arxiv.org/abs/2603.08941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LocallyTestable
public import PaperLib.InformationTheory.Coding.QuantumLTC
public import Papers.arxiv_2603_08941.Equivalence

/-!
# Section 4: Application — Explicit Asymptotically-Good Zero-Knowledge Locally-Testable Codes

This module formalizes Section 4 (`\label{s:app}`, *"Application: Explicit Asymptotically-Good
Zero-knowledge Locally-Testable Codes"*) of Noga Ron-Zewi and Mor Weiss,
*"Zero-knowledge and Quantum CSS Codes Are Equivalent"* (`arXiv:2603.08941v2`, lines 264–324) on
canonical shared carriers:

1. **Locally-Testable Codes ($q$-LTCs)** (Definition 4.1, lines 270–278):
   * Reuses the canonical `InformationTheory.LocalQueryRule`, `InformationTheory.LocalTester`, and
     `InformationTheory.IsLocallyTestableCode C q (1 / 4)` from
     `PaperLib.InformationTheory.Coding.LocallyTestable` (completeness
     $\mathbb{P}[T(w) = \mathrm{accept}] = 1$ for $w \in C$ and soundness
     $\mathbb{P}[T(w) = \mathrm{reject}] \ge \frac{1}{4} \cdot \frac{\Delta(w, C)}{n}$ for
     $w \notin C$).
2. **Single-code CSS-to-ZK-LTC reduction and Remark 4.5** (lines 300–304 and 320–324):
   * `exists_zk_ltc_of_lt_cssDist` and `exists_zk_ltc_of_isCSSCode`: proved strictly under standard
     Lean axioms over every finite field $\mathbb{F}$. Any quantum CSS code $(C_X, C_Z)$ in
     $\mathbb{F}^n$ whose $X$-component $C_X$ is $q$-query locally testable with soundness $1/4$
     (without requiring $C_Z$ to be locally testable, as noted in Remark 4.5, lines 320–324) and
     has distance $d = d_{\mathrm{CSS}}(C_X, C_Z) \ge 3$ admits a generator matrix
     $G \in \mathbb{F}^{n \times k}$ for $C_X$ whose $k'$-randomized encoding map is $(d - 1)$-ZK
     and decodable from $\lfloor (d - 1) / 2 \rfloor$ errors.
3. **Asymptotically-good constant-query quantum LTCs and ZK-LTCs** (Theorem 4.2, lines 288–290;
Corollary 4.3,
   lines 300–304; Remark 4.4, lines 306–318):
   * `exists_asymptoticallyGood_css_ltc_family`: 1-to-1 subspace-pair CSS formulation of
     Theorem 4.2 over $\mathbb{F}_2$ (`ZMod 2`), proved strictly
     under standard Lean axioms conditional on the explicit hypothesis
     `(h : PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture)`
     via `PaperLib.InformationTheory.constantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture_iff`
     and `PaperLib.InformationTheory.isConstantQueryAsymptoticallyGoodBinaryQuantumLTC_iff`.
   * `exists_asymptoticallyGood_zk_ltc_family`: Corollary 4.3, proved over
     $\mathbb{F}_2$ (`ZMod 2`) strictly under standard Lean axioms conditional on
     `(h : PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture)`
     by combining
     `PaperLib.InformationTheory.exists_constantQuery_asymptoticallyGood_binary_quantumLTC_tail`
     with Corollary 3.2 (`exists_zk_ltc_of_isCSSCode`). Yields a strictly increasing sequence of
     block lengths $n_m \ge 2$, a constant query complexity $q \in \mathbb{N}$, binary linear codes
     $C_m \subseteq \mathbb{F}_2^{n_m}$ that are $q$-query locally testable with soundness $1/4$,
     generator matrices $G_m \in \mathbb{F}_2^{n_m \times k_m}$, and message dimensions
     $k'_m = \Theta(n_m)$ whose $k'_m$-randomized encoding maps are $t_m$-ZK with
     $t_m \ge \delta_{\mathrm{zk}} n_m$, $q < t_m$, and decodable from
     $e_m \ge \delta_{\mathrm{dec}} n_m$ errors.
4. **Non-degenerate intended-domain ZK-LTC witness**:
   * `exists_zk_ltc_steane_fin_seven_zmod_two`: proved strictly under standard Lean axioms by
     instantiating `exists_zk_ltc_of_isCSSCode` on the Steane $\llbracket 7, 1, 3 \rrbracket$
     binary CSS code ($C_X = C_Z \ne \top$, $k = 4$, $k' = 1$, $d = 3$, $t = 2$, $e = 1$, $q = 4$).

## Main declarations

* `Papers.arxiv_2603_08941.exists_zk_ltc_of_lt_cssDist`,
  `Papers.arxiv_2603_08941.exists_zk_ltc_of_isCSSCode`: single-code CSS-to-ZK-LTC bridge and
  Remark 4.5 (`main.tex:320-324`) over any finite field, under standard Lean axioms.
* `Papers.arxiv_2603_08941.exists_asymptoticallyGood_css_ltc_family`: Theorem 4.2
  (`\label{t:css-codes-constant}`, `main.tex:288-290`) in subspace-pair CSS notation over
  $\mathbb{F}_2$ (`ZMod 2`), proved strictly under standard Lean axioms conditional on
  `PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture`.
* `Papers.arxiv_2603_08941.exists_asymptoticallyGood_zk_ltc_family`: Corollary 4.3
  (`\label{cor:zk-ltc}`, `main.tex:300-304`) over $\mathbb{F}_2$ (`ZMod 2`), proved strictly under
  standard Lean axioms conditional on
  `PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture` by
  combining
  `PaperLib.InformationTheory.exists_constantQuery_asymptoticallyGood_binary_quantumLTC_tail` with
  Corollary 3.2.
* `Papers.arxiv_2603_08941.exists_zk_ltc_steane_fin_seven_zmod_two`: non-degenerate Steane
  $\llbracket 7, 1, 3 \rrbracket$ ZK-LTC witness under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2603.08941v2`, Section 4 `\label{s:app}`):
  * Definition 4.1 (`\label{def:ltc}`, lines 270–278):
    `InformationTheory.LocalQueryRule`, `InformationTheory.LocalTester`,
    `InformationTheory.IsLocallyTestableCode` (with soundness $1/4$).
  * Theorem 4.2 (`\label{t:css-codes-constant}`, lines 288–290):
    `exists_asymptoticallyGood_css_ltc_family` (conditioned on
    `PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture` from
    `PaperLib.InformationTheory.Coding.QuantumLTC`).
  * Corollary 4.3 (`\label{cor:zk-ltc}`, lines 300–304):
    `exists_zk_ltc_of_isCSSCode`, `exists_asymptoticallyGood_zk_ltc_family` (conditioned on
    `PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture`).
  * Remark 4.4 (`\begin{remarkk}`, lines 306–318): informal literature comparison citing
    `{DLV24, KP25, WLH25}` ($\Omega(n / \log^3 n)$-ZK with $O(\log^3 n)$ queries at constant
    soundness, or $O(1)$ queries with $\Omega(1 / \log^3 n)$ rejection probability).
  * Remark 4.5 (`\begin{remarkk}`, lines 320–324): `exists_zk_ltc_of_lt_cssDist`,
    `exists_zk_ltc_of_isCSSCode` (local testability required only for $C_X$).

## Scope and axioms

* All results in this module are proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) with zero custom or megatheorem axioms.
* `exists_zk_ltc_of_lt_cssDist`, `exists_zk_ltc_of_isCSSCode`, and
  `exists_zk_ltc_steane_fin_seven_zmod_two` are unconditional.
* `exists_asymptoticallyGood_css_ltc_family` and `exists_asymptoticallyGood_zk_ltc_family` take
  `(h : PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture)` as
  an explicit hypothesis covering the unrefereed and conditional 2026 preprints
  `{BafnaLN26, CHLT, CohenLRTT26, GayJ26}` cited in Theorem 4.2 (`main.tex:287-290`, Footnote 2).

## Modeling boundaries

* Definition 4.1 (`InformationTheory.IsLocallyTestableCode`) models non-adaptive randomized
  $q$-query local testers.
* Theorem 4.2 (`\label{t:css-codes-constant}`, lines 288–290) and Corollary 4.3
  (`\label{cor:zk-ltc}`, lines 300–304) are formalized as existential statements over infinite
  families of binary CSS codes and generator matrices over $\mathbb{F}_2$ (`ZMod 2`), omitting
  complexity-theoretic polynomial-time Turing-machine explicitness and taking
  `PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture`
  explicitly.
* Remark 4.4 (lines 306–318, citing `{DLV24, KP25, WLH25}`) is an informal literature comparison
  remark; Remark 4.5 (lines 320–324) is captured directly by `exists_zk_ltc_of_lt_cssDist` and
  `exists_zk_ltc_of_isCSSCode`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_08941

open Finset Function Matrix Set

/-! ### 1. Single-Code CSS-to-ZK-LTC Reduction and Remark 4.5 -/

section CSSToZKLTCBridge

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k k' q t e : ℕ}

/-- General single-code CSS-to-ZK-LTC transformation (Remark 4.5, `main.tex:320-324`): if
$(C_X, C_Z)$ is a quantum CSS code in $\mathbb{F}^n$ with $k = \dim C_X$,
$k' = k - \dim C_Z^\perp > 0$, $t < n$, $d_Z(C_X, C_Z) > t$, and $d_X(C_X, C_Z) > 2e$, and $C_X$
is $q$-query locally testable with soundness $1/4$ (without requiring $C_Z$ to be locally
testable), then there exists a generator matrix $G \in \mathbb{F}^{n \times k}$ for $C_X$ whose
last $k - k'$ columns span $C_Z^\perp$ such that $C_X$ is a $q$-LTC and the $k'$-randomized
encoding map for $G$ is $t$-Zero-Knowledge and decodable from $e$ errors. -/
theorem exists_zk_ltc_of_lt_cssDist
    {C_X C_Z : TauCeti.LinearCode F (Fin n)} (hcss : IsCSSCode C_X C_Z)
    (hk : Module.finrank F C_X = k) (hk' : k' = k - Module.finrank F C_Z.euclideanDual)
    (hk0 : 0 < k') (ht : t < n)
    (hdZ : t < cssDistZ C_X C_Z) (hdX : 2 * e < cssDistX C_X C_Z)
    (hltcX : InformationTheory.IsLocallyTestableCode (C_X : Set (Fin n → F)) q (1 / 4)) :
    ∃ G : Matrix (Fin n) (Fin k) F,
      IsGeneratorMatrix C_X G ∧
      zkRandSubspace G k' = C_Z.euclideanDual ∧
      InformationTheory.IsLocallyTestableCode (C_X : Set (Fin n → F)) q (1 / 4) ∧
      IsZeroKnowledgeEncoding G k' t ∧
      IsDecodableFromErrors G k' e := by
  obtain ⟨G, hG, hZ, hdec, hzk⟩ :=
    exists_isGeneratorMatrix_css_to_zk_equiv hcss hk hk' hk0 ht e
  exact ⟨G, hG, hZ, hltcX, hzk.mp hdZ, hdec.mp hdX⟩

/-- Single-code CSS-to-ZK-LTC bridge at distance $d = d_{\mathrm{CSS}}(C_X, C_Z) \ge 3$
(Remark 4.5, `main.tex:320-324`): for any CSS code $(C_X, C_Z)$ in $\mathbb{F}^n$ with
$k = \dim C_X$, $k' = k - \dim C_Z^\perp > 0$, $d_{\mathrm{CSS}}(C_X, C_Z) \ge 3$, and $C_X$ a
$q$-query locally testable code with soundness $1/4$ (requiring local testability only of $C_X$),
there exists a generator matrix $G \in \mathbb{F}^{n \times k}$ for $C_X$ whose last $k - k'$
columns span $C_Z^\perp$ such that $0 < k' < k$ and the $k'$-randomized encoding map for $G$ is
$(d_{\mathrm{CSS}}(C_X, C_Z) - 1)$-Zero-Knowledge and decodable from
$\lfloor (d_{\mathrm{CSS}}(C_X, C_Z) - 1) / 2 \rfloor$ errors. -/
theorem exists_zk_ltc_of_isCSSCode
    {C_X C_Z : TauCeti.LinearCode F (Fin n)} (hcss : IsCSSCode C_X C_Z)
    (hk : Module.finrank F C_X = k) (hk' : k' = k - Module.finrank F C_Z.euclideanDual)
    (hk0 : 0 < k') (hd : 3 ≤ cssDist C_X C_Z)
    (hltcX : InformationTheory.IsLocallyTestableCode (C_X : Set (Fin n → F)) q (1 / 4)) :
    ∃ G : Matrix (Fin n) (Fin k) F,
      IsGeneratorMatrix C_X G ∧
      zkRandSubspace G k' = C_Z.euclideanDual ∧
      InformationTheory.IsLocallyTestableCode (C_X : Set (Fin n → F)) q (1 / 4) ∧
      (0 < k' ∧ k' < k) ∧
      IsZeroKnowledgeEncoding G k' (cssDist C_X C_Z - 1) ∧
      IsDecodableFromErrors G k' ((cssDist C_X C_Z - 1) / 2) := by
  have hlog_eq : cssLogicalDim C_X C_Z = k' := by
    rw [cssLogicalDim_def, hk, hk']
  have hlog_pos : 0 < cssLogicalDim C_X C_Z := hlog_eq.symm ▸ hk0
  have hdZ_ge : cssDist C_X C_Z ≤ cssDistZ C_X C_Z :=
    cssDist_le_cssDistZ C_X C_Z
  have hdX_ge : cssDist C_X C_Z ≤ cssDistX C_X C_Z :=
    cssDist_le_cssDistX C_X C_Z
  have hdZ_gt1 : 1 < cssDistZ C_X C_Z := by omega
  have hk_lt : k' < k := by
    have hlt := hcss.cssLogicalDim_lt_finrank_of_one_lt_cssDistZ hlog_pos hdZ_gt1
    rwa [hlog_eq, hk] at hlt
  have hd_le_n : cssDist C_X C_Z ≤ n := cssDist_le_card C_X C_Z
  have ht_lt_n : cssDist C_X C_Z - 1 < n := by omega
  have ht_lt_dZ : cssDist C_X C_Z - 1 < cssDistZ C_X C_Z := by omega
  have he_lt_dX : 2 * ((cssDist C_X C_Z - 1) / 2) < cssDistX C_X C_Z := by omega
  obtain ⟨G, hG, hZ, hltc, hzk, hdec⟩ :=
    exists_zk_ltc_of_lt_cssDist hcss hk hk' hk0 ht_lt_n ht_lt_dZ he_lt_dX hltcX
  exact ⟨G, hG, hZ, hltc, ⟨hk0, hk_lt⟩, hzk, hdec⟩

end CSSToZKLTCBridge

/-! ### 2. Theorem 4.2 and Corollary 4.3: Asymptotically-Good Quantum LTCs and ZK-LTCs -/

section AsymptoticallyGoodZKLTCs

/-- **Asymptotically-good quantum LTCs** (Theorem 4.2 `\label{t:css-codes-constant}`,
`main.tex:288-290`, proved strictly under standard Lean axioms conditional on
`(h : PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture)`):
assuming `PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture`,
there exists an infinite family of binary CSS codes $(C_{X, m}, C_{Z, m})$ on strictly increasing
block lengths $n_m \ge 2$ with constant rate $\rho \le \mathrm{cssRate}(C_{X, m}, C_{Z, m})$,
linear distance $\delta n_m \le d_{\mathrm{CSS}}(C_{X, m}, C_{Z, m})$, and $O(1)$-query local
testability of both $C_{X, m}$ and $C_{Z, m}$ with soundness $1/4$ (a constant query count $q$).

Note: Theorem 4.2 (`main.tex:287-290`, Footnote 2) cites the unrefereed and conditional 2026
preprints `{BafnaLN26, CHLT, CohenLRTT26, GayJ26}`, so this existence claim is taken as the
explicit hypothesis `h`. -/
theorem exists_asymptoticallyGood_css_ltc_family
    (h : PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture) :
    ∃ (n : ℕ → ℕ) (q : ℕ)
      (C_X C_Z : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
      (ρ δ : ℝ),
      StrictMono n ∧ 2 ≤ n 0 ∧ 0 < ρ ∧ 0 < δ ∧
      ∀ m : ℕ,
        IsCSSCode (C_X m) (C_Z m) ∧
        ρ ≤ cssRate (C_X m) (C_Z m) ∧
        δ * (n m : ℝ) ≤ (cssDist (C_X m) (C_Z m) : ℝ) ∧
        InformationTheory.IsLocallyTestableCode (C_X m : Set (Fin (n m) → ZMod 2)) q (1 / 4) ∧
        InformationTheory.IsLocallyTestableCode (C_Z m : Set (Fin (n m) → ZMod 2)) q (1 / 4) := by
  obtain ⟨n, rX, rZ, q, Q, ρ, δ, hfam⟩ :=
    PaperLib.InformationTheory.constantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture_iff.mp h
  rw [PaperLib.InformationTheory.isConstantQueryAsymptoticallyGoodBinaryQuantumLTC_iff] at hfam
  obtain ⟨hmono, hn0, hρ, hδ, hall⟩ := hfam
  refine ⟨n, q, fun m ↦ (Q m).codeX, fun m ↦ (Q m).codeZ, ρ, δ,
    hmono, hn0, hρ, hδ, fun m ↦ ?_⟩
  rcases hall m with ⟨hrate, hdist, hltc⟩
  have hcss : IsCSSCode (Q m).codeX (Q m).codeZ := isCSSCode_codeX_codeZ (Q m)
  have hnm_ge : 2 ≤ n m := hn0.trans (hmono.monotone (Nat.zero_le m))
  have hn_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrate' : ρ ≤ cssRate (Q m).codeX (Q m).codeZ := by
    rw [hcss.cssRate_eq_cssLogicalDim_div, cssLogicalDim_codeX_codeZ, le_div_iff₀ hn_pos]
    exact hrate
  have hdist' : δ * (n m : ℝ) ≤ (cssDist (Q m).codeX (Q m).codeZ : ℝ) := by
    rw [cssDist_codeX_codeZ]
    exact hdist
  rcases (InformationTheory.isLocallyTestableCSSCode_iff (Q m) q (1 / 4)).mp hltc with
    ⟨hltcX, hltcZ⟩
  exact ⟨hcss, hrate', hdist', hltcX, hltcZ⟩

/-- **Asymptotically-good Zero-Knowledge Locally-Testable Codes** (Corollary 4.3
`\label{cor:zk-ltc}`, `main.tex:300-304`, proved strictly under standard Lean axioms conditional on
`(h : PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture)`):
combining
`PaperLib.InformationTheory.exists_constantQuery_asymptoticallyGood_binary_quantumLTC_tail` with
the CSS-to-ZK equivalence (`exists_zk_ltc_of_isCSSCode`) yields a strictly increasing sequence of
block lengths $n_m \ge 2$, a constant query complexity $q \in \mathbb{N}$, a family of binary linear
codes $C_m \subseteq \mathbb{F}_2^{n_m}$ of dimension $k_m = \dim C_m$, message dimensions
$k'_m = \Theta(n_m)$, generator matrices $G_m \in \mathbb{F}_2^{n_m \times k_m}$ for $C_m$, ZK
thresholds $t_m$, error-correction thresholds $e_m$, and positive real constants
$\rho_0, \delta_{\mathrm{zk}}, \delta_{\mathrm{dec}} > 0$ such that for every $m \in \mathbb{N}$:
1. $2 \le n_m$,
2. $C_m$ is a $q$-query locally testable code with soundness $1/4$,
3. $\dim_{\mathbb{F}_2} C_m = k_m$ and $G_m$ is a generator matrix for $C_m$,
4. $0 < k'_m < k_m$ and $\rho_0 n_m \le k'_m \le n_m$,
5. the $k'_m$-randomized encoding map for $G_m$ is $t_m$-Zero-Knowledge with
   $\delta_{\mathrm{zk}} n_m \le t_m < n_m$ and $q < t_m$, and
6. the $k'_m$-randomized encoding map for $G_m$ is decodable from $e_m$ errors with
   $\delta_{\mathrm{dec}} n_m \le e_m$.

Note: Remark 4.4 (`main.tex:306-318`) observes that weaker parameters ($\Omega(n / \log^3 n)$-ZK
with $O(\log^3 n)$ queries at constant soundness) follow from `{DLV24, KP25, WLH25}`; the
$O(1)$-query linear-distance family of Theorem 4.2 relies on the unrefereed and conditional 2026
preprints `{BafnaLN26, CHLT, CohenLRTT26, GayJ26}`, so `h` is taken explicitly. -/
theorem exists_asymptoticallyGood_zk_ltc_family
    (h : PaperLib.InformationTheory.ConstantQueryAsymptoticallyGoodBinaryQuantumLTCConjecture) :
    ∃ (n k k' t e : ℕ → ℕ) (q : ℕ)
      (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
      (G : ∀ m, Matrix (Fin (n m)) (Fin (k m)) (ZMod 2))
      (ρ₀ δ_zk δ_dec : ℝ),
      StrictMono n ∧ 0 < ρ₀ ∧ 0 < δ_zk ∧ 0 < δ_dec ∧
      ∀ m : ℕ,
        2 ≤ n m ∧
        InformationTheory.IsLocallyTestableCode (C m : Set (Fin (n m) → ZMod 2)) q (1 / 4) ∧
        (Module.finrank (ZMod 2) (C m) = k m ∧ IsGeneratorMatrix (C m) (G m)) ∧
        (0 < k' m ∧ k' m < k m ∧ ρ₀ * (n m : ℝ) ≤ (k' m : ℝ) ∧ (k' m : ℝ) ≤ (n m : ℝ)) ∧
        (IsZeroKnowledgeEncoding (G m) (k' m) (t m) ∧
          δ_zk * (n m : ℝ) ≤ (t m : ℝ) ∧ t m < n m ∧ q < t m) ∧
        (IsDecodableFromErrors (G m) (k' m) (e m) ∧ δ_dec * (n m : ℝ) ≤ (e m : ℝ)) := by
  obtain ⟨n, rX, rZ, q, Q, ρ₀, δ₀, hmono, hρ₀, hδ₀, hall⟩ :=
    PaperLib.InformationTheory.exists_constantQuery_asymptoticallyGood_binary_quantumLTC_tail h
  let C_X : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)) := fun m ↦ (Q m).codeX
  let C_Z : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)) := fun m ↦ (Q m).codeZ
  let k : ℕ → ℕ := fun m ↦ Module.finrank (ZMod 2) (C_X m)
  let k' : ℕ → ℕ := fun m ↦ cssLogicalDim (C_X m) (C_Z m)
  let t : ℕ → ℕ := fun m ↦ cssDist (C_X m) (C_Z m) - 1
  let e : ℕ → ℕ := fun m ↦ (cssDist (C_X m) (C_Z m) - 1) / 2
  have hk'_eq : ∀ m : ℕ, k' m = (Q m).logicalQubits := fun m ↦
    cssLogicalDim_codeX_codeZ (Q m)
  have hd_eq : ∀ m : ℕ, cssDist (C_X m) (C_Z m) = (Q m).minDist := fun m ↦
    cssDist_codeX_codeZ (Q m)
  have hk'_pos_all : ∀ m : ℕ, 0 < k' m := by
    intro m
    rcases hall m with ⟨hn2, hrate, _hdist, _hd3, _hqlt, _hltc⟩
    have hn_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos_real : (0 : ℝ) < (k' m : ℝ) := by
      rw [hk'_eq m]
      exact (mul_pos hρ₀ hn_pos).trans_le hrate
    exact Nat.cast_pos.mp hpos_real
  have hG_exists : ∀ m : ℕ,
      ∃ G : Matrix (Fin (n m)) (Fin (k m)) (ZMod 2),
        IsGeneratorMatrix (C_X m) G ∧
        zkRandSubspace G (k' m) = (C_Z m).euclideanDual ∧
        InformationTheory.IsLocallyTestableCode (C_X m : Set (Fin (n m) → ZMod 2)) q (1 / 4) ∧
        (0 < k' m ∧ k' m < k m) ∧
        IsZeroKnowledgeEncoding G (k' m) (t m) ∧
        IsDecodableFromErrors G (k' m) (e m) := by
    intro m
    rcases hall m with ⟨_hn2, _hrate, _hdist, hd3, _hqlt, hltc⟩
    have hcss : IsCSSCode (C_X m) (C_Z m) := isCSSCode_codeX_codeZ (Q m)
    have hd3' : 3 ≤ cssDist (C_X m) (C_Z m) := (hd_eq m).symm ▸ hd3
    have hltcX : InformationTheory.IsLocallyTestableCode
        (C_X m : Set (Fin (n m) → ZMod 2)) q (1 / 4) :=
      (InformationTheory.isLocallyTestableCSSCode_iff (Q m) q (1 / 4)).mp hltc |>.1
    exact exists_zk_ltc_of_isCSSCode hcss rfl rfl (hk'_pos_all m) hd3' hltcX
  choose G hG using hG_exists
  refine ⟨n, k, k', t, e, q, C_X, G, ρ₀, δ₀ / 2, δ₀ / 4,
    hmono, hρ₀, by positivity, by positivity, fun m ↦ ?_⟩
  rcases hall m with ⟨hn2, hrate, hdist, hd3, hqlt, _hltc⟩
  rcases hG m with ⟨hG_gen, _hZ, hltcX, ⟨hk'_pos, hk'_lt⟩, hzk, hdec⟩
  have hk'_lower : ρ₀ * (n m : ℝ) ≤ (k' m : ℝ) := by
    rw [hk'_eq m]
    exact hrate
  have hk'_upper : (k' m : ℝ) ≤ (n m : ℝ) :=
    Nat.cast_le.mpr (cssLogicalDim_le_card (C_X m) (C_Z m))
  have hd_le_n : cssDist (C_X m) (C_Z m) ≤ n m := cssDist_le_card (C_X m) (C_Z m)
  have hd3' : 3 ≤ cssDist (C_X m) (C_Z m) := (hd_eq m).symm ▸ hd3
  have ht_lt_n : t m < n m := by
    change cssDist (C_X m) (C_Z m) - 1 < n m
    omega
  have hqlt' : q < t m := by
    change q < cssDist (C_X m) (C_Z m) - 1
    rw [hd_eq m]
    exact hqlt
  have ht_lower : (δ₀ / 2) * (n m : ℝ) ≤ (t m : ℝ) := by
    have hnat : cssDist (C_X m) (C_Z m) ≤ 2 * t m := by
      change cssDist (C_X m) (C_Z m) ≤ 2 * (cssDist (C_X m) (C_Z m) - 1)
      omega
    have hreal : (cssDist (C_X m) (C_Z m) : ℝ) ≤ 2 * (t m : ℝ) := by
      exact_mod_cast hnat
    have hdist' : δ₀ * (n m : ℝ) ≤ (cssDist (C_X m) (C_Z m) : ℝ) := by
      rw [hd_eq m]
      exact hdist
    linarith
  have he_lower : (δ₀ / 4) * (n m : ℝ) ≤ (e m : ℝ) := by
    have hnat : cssDist (C_X m) (C_Z m) ≤ 4 * e m := by
      change cssDist (C_X m) (C_Z m) ≤ 4 * ((cssDist (C_X m) (C_Z m) - 1) / 2)
      omega
    have hreal : (cssDist (C_X m) (C_Z m) : ℝ) ≤ 4 * (e m : ℝ) := by
      exact_mod_cast hnat
    have hdist' : δ₀ * (n m : ℝ) ≤ (cssDist (C_X m) (C_Z m) : ℝ) := by
      rw [hd_eq m]
      exact hdist
    linarith
  exact ⟨hn2, hltcX, ⟨rfl, hG_gen⟩, ⟨hk'_pos, hk'_lt, hk'_lower, hk'_upper⟩,
    ⟨hzk, ht_lower, ht_lt_n, hqlt'⟩, ⟨hdec, he_lower⟩⟩

end AsymptoticallyGoodZKLTCs

/-! ### 3. Non-Degenerate Intended-Domain Binary ZK-LTC Witness -/

section ConcreteZKLTCWitness

/-- Non-degenerate binary ZK-LTC witness on $\mathrm{Fin}\ 7 \to \mathrm{ZMod}\ 2$ proved strictly
under standard Lean axioms: instantiating `exists_zk_ltc_of_isCSSCode` on the Steane
$\llbracket 7, 1, 3 \rrbracket$ binary CSS code (whose check code $C_X = C_Z$ is the proper
$[7, 4, 3]$ Hamming code, $C_X \ne \top$) yields a $4$-query locally testable linear code equipped
with a generator matrix $G \in (\mathrm{ZMod}\ 2)^{7 \times 4}$ whose $1$-randomized encoding map
is $2$-Zero-Knowledge and decodable from $1$ error. -/
theorem exists_zk_ltc_steane_fin_seven_zmod_two :
    ∃ G : Matrix (Fin 7) (Fin 4) (ZMod 2),
      InformationTheory.steaneTauCetiCSSCode.codeX ≠ ⊤ ∧
      InformationTheory.IsLocallyTestableCode
        (InformationTheory.steaneTauCetiCSSCode.codeX : Set (Fin 7 → ZMod 2)) 4 (1 / 4) ∧
      IsGeneratorMatrix InformationTheory.steaneTauCetiCSSCode.codeX G ∧
      zkRandSubspace G 1 = InformationTheory.steaneTauCetiCSSCode.codeZ.euclideanDual ∧
      IsZeroKnowledgeEncoding G 1 2 ∧
      IsDecodableFromErrors G 1 1 := by
  have hcss := isCSSCode_steane
  have hdim_sum := Submodule.finrank_add_finrank_euclideanDual
    InformationTheory.steaneTauCetiCSSCode.codeX
  have hdual_eq : InformationTheory.steaneTauCetiCSSCode.codeX.euclideanDual =
      InformationTheory.steaneTauCetiCSSCode.codeZ.euclideanDual :=
    congrArg Submodule.euclideanDual InformationTheory.steaneTauCetiCSSCode_codeX_eq_codeZ
  have hlog := cssLogicalDim_steane
  rw [cssLogicalDim_def, ← hdual_eq] at hlog
  rw [Fintype.card_fin] at hdim_sum
  have hk : Module.finrank (ZMod 2) InformationTheory.steaneTauCetiCSSCode.codeX = 4 := by
    omega
  have hk' : 1 = 4 - Module.finrank (ZMod 2)
      InformationTheory.steaneTauCetiCSSCode.codeZ.euclideanDual := by
    rw [← hdual_eq]
    omega
  have hd : 3 ≤ cssDist InformationTheory.steaneTauCetiCSSCode.codeX
      InformationTheory.steaneTauCetiCSSCode.codeZ := by
    rw [cssDist_steane]
  obtain ⟨G, hG, hZ, hltc, _hklt, hzk, hdec⟩ :=
    exists_zk_ltc_of_isCSSCode hcss hk hk' (by decide : 0 < 1) hd
      InformationTheory.isLocallyTestableCode_steaneCode
  rw [cssDist_steane] at hzk hdec
  exact ⟨G, InformationTheory.steaneTauCetiCSSCode_codeX_ne_top, hltc, hG, hZ, hzk, hdec⟩

end ConcreteZKLTCWitness

end Papers.arxiv_2603_08941
