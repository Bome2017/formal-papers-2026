module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sisi Miao, Laurent Schmalen,
   "Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes",
   arXiv:2607.13719 (v1), https://arxiv.org/abs/2607.13719v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13719.ChannelModels
public import Papers.arxiv_2607_13719.ProductCodes

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterative BDD of Generalized Product Codes, Error-and-Erasure Decoding, and Miscorrections

This module formalizes Iterative Bounded Distance Decoding (iBDD) for Generalized Product Codes
(GPCs) and 2D Product Codes (PCs), Error-and-Erasure Decoding (EaED), Forney's one-step algebraic
EaE decoder, genie-aided ideal EaED, and the component-code miscorrection analysis from Sections III
and IV (plus the 2D Forney sweeps used in Section VII) of Sisi Miao and Laurent Schmalen,
*Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes*
(`arXiv:2607.13719v1`), under standard Lean axioms:

1. **Iterative Bounded Distance Decoding (iBDD) of GPCs** (Section III,
   Algorithms 1 and 2):
   - Zero-syndrome check-node validity predicate `gpcAllValid` (equivalent to `y ∈ G.code`),
     sequential single-check-node BDD update `gpcIbddCNStep` updating `y` along `G.phiCV j` with
     exact flipped-bit count identity and $\mathrm{d}(\bm{y}, \bm{y}') \le t$ bound, sequential
     $M$-check-node pass `gpcIbddSweep`, and $L$-iteration decoder `gpcIbdd` with early stopping
     when all check nodes are valid (`\label{alg:iBDD}`, line 27).
   - Fixed-point theorems `gpcIbddCNStep_eq_self_of_mem_code`, `gpcIbddSweep_eq_self_of_mem_code`,
     and `gpcIbdd_eq_self_of_mem_code` when $2t + 1 \le d_{\mathrm{min}}$.
   - 2D Product Code row and column BDD sweeps `ibddRowSweep`, `ibddColSweep`, full iteration
     `ibddStep`, $L$-iteration `ibddRun`, their codeword fixed-point theorems, and the exact
     coordinate correspondence via `finProdFinEquiv` between the sequential $2n$-check-node sweep
     `gpcIbddSweep (pcGeneralizedProductCode C) t` (and `gpcIbdd`) and 2D `ibddStep` (and
     `ibddRun`).
   - Windowed iBDD schedule for spatially coupled (SC) GPCs with window
     width $W$ and shift step $\omega$ (`windowStartIndex`, `activeWindowCNs`,
     `card_activeWindowCNs`), and syndrome-domain memory $M_{\mathrm{iBDD}} = N + btM$
     (`ibddMemory`).
2. **Error-and-Erasure Decoding (EaED), Forney Decoding, Genie-Aided Ideal EaED, and Miscorrection
   Analysis** (Section IV, Algorithm 3):
   - List-size formula `eaedListSize` ($J = 1$ for $E = 0$, $J = \min\{2^{E-1}, \mathcal{J}\}$ for
     $E > 0$), matching $\max\{1, \min\{2^{E-1}, \mathcal{J}\}\}$ (`\label{alg:eaed}`, line 16).
   - Complementary filling patterns `complementPattern`, erasure substitution `fillErasures`, and
     the exact complementary distance-sum identity
     $\mathrm{d}(\bm{y}^{(1)}, \bm{x}) + \mathrm{d}(\bm{y}^{(2)}, \bm{x}) = 2U + E$.
   - Single-pair EaED recovery within $2U + E \le 2t + 1$, zero-miscorrection uniqueness of
     $\mathrm{argmin}_{\bm{c} \in \mathcal{C}} \mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c})$
     when $2U + E < d_{\mathrm{min}}$, and impossibility of recovery when $U > t$.
   - BDD idempotence (`bdd_idem`), the miscorrection error-increase bound
     $\mathrm{d}(\mathrm{BDD}(\bm{y}), \bm{x}) \le \mathrm{d}(\bm{y}, \bm{x}) + t$
     (`hammingDist_bdd_le_add_t`) with tight triangle-inequality and disjoint-flip characterizations
     (`hammingDist_bdd_eq_add_t_iff`), the even-code parity theorem explaining eBCH miscorrection
     suppression when $U + t$ is odd (`even_hammingDist_add_hammingDist_of_isEven`,
     `hammingDist_le_sub_one_of_isEven_of_odd_add`), and asymptotic approximations
     `bddMiscorrectionApprox` ($\frac{1}{t!}$) and `eaedMiscorrectionApprox`
     ($1 - (1 - \frac{1}{t!})^2$).
   - Forney's one-step algebraic EaE decoder `forneyEaED`, ternary output rule `forneyWord`
     (returning $\bm{c}$ on success and $\bm{y}$ on failure, lines 221–226), 2D Product Code sweeps
     `forneyRowSweep` and `forneyColSweep` (used in Section VII's erase-and-iterate analysis,
     lines 799–806), and genie-aided `idealEaED` (lines 232–240).

## Main declarations

- `Papers.arxiv_2607_13719.gpcAllValid`, `Papers.arxiv_2607_13719.gpcIbddCNStep`,
  `Papers.arxiv_2607_13719.gpcIbddSweep`, `Papers.arxiv_2607_13719.gpcIbdd`,
  `Papers.arxiv_2607_13719.gpcIbdd_eq_self_of_mem_code`,
  `Papers.arxiv_2607_13719.gpcIbddSweep_pcGeneralizedProductCode_comp_finProdFinEquiv`,
  `Papers.arxiv_2607_13719.gpcIbdd_pcGeneralizedProductCode_comp_finProdFinEquiv`.
- `Papers.arxiv_2607_13719.ibddRowSweep`, `Papers.arxiv_2607_13719.ibddColSweep`,
  `Papers.arxiv_2607_13719.ibddStep`, `Papers.arxiv_2607_13719.ibddRun`,
  `Papers.arxiv_2607_13719.ibddStep_eq_self_of_mem_productCode`,
  `Papers.arxiv_2607_13719.hammingDist_bdd_le`,
  `Papers.arxiv_2607_13719.windowStartIndex`, `Papers.arxiv_2607_13719.activeWindowCNs`,
  `Papers.arxiv_2607_13719.ibddMemory`.
- `Papers.arxiv_2607_13719.eaedListSize`, `Papers.arxiv_2607_13719.complementPattern`,
  `Papers.arxiv_2607_13719.fillErasures`,
  `Papers.arxiv_2607_13719.hammingDist_fillErasures_add_complementPattern`,
  `Papers.arxiv_2607_13719.bdd_fillErasures_eq_or_complementPattern_eq`,
  `Papers.arxiv_2607_13719.nonErasedDist_lt_of_two_mul_add_erasureCount_lt`,
  `Papers.arxiv_2607_13719.bdd_fillErasures_ne_of_gt`,
  `Papers.arxiv_2607_13719.hammingDist_bdd_le_add_t`,
  `Papers.arxiv_2607_13719.hammingDist_bdd_eq_add_t_iff`,
  `Papers.arxiv_2607_13719.even_hammingDist_add_hammingDist_of_isEven`.
- `Papers.arxiv_2607_13719.forneyEaED`, `Papers.arxiv_2607_13719.forneyWord`,
  `Papers.arxiv_2607_13719.forneyRowSweep`, `Papers.arxiv_2607_13719.forneyColSweep`,
  `Papers.arxiv_2607_13719.idealEaED`,
  `Papers.arxiv_2607_13719.bddMiscorrectionApprox`,
  `Papers.arxiv_2607_13719.eaedMiscorrectionApprox`.

## Source correspondence

- `content.tex`:
  - Section III (`\label{sec:iBDD}`, lines 156–185), `algorithms/iBDD.tex`,
    and `algorithms/iBDDwindow.tex`
  - Section IV (`\label{sec:EaED}`, lines 187–334) and `algorithms/EaED.tex`
  - Section VII-A (`\label{theorem:smallKL}`, algebraic erase-and-iterate row/column recovery,
    lines 799–806)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13719

open Finset Set TauCeti

/-!
### Section III: Iterative Bounded Distance Decoding (iBDD) of GPCs

Source: `content.tex` lines 156–185, `algorithms/iBDD.tex`, and `algorithms/iBDDwindow.tex`.
-/

section BddFlipBound

/-- **Per-check-node bit-flip bound in BDD**: for every component code $C$, radius $t$, and word
`y : ι → ZMod 2`, Bounded Distance Decoding flips at most $t$ bits, i.e.,
$\mathrm{d}(\bm{y}, \mathrm{BDD}(\bm{y})) \le t$. -/
theorem hammingDist_bdd_le {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 2)) (t : ℕ) (y : ι → ZMod 2) :
    hammingDist y (bdd C t y) ≤ t := by
  by_cases h : ∃ c ∈ C, hammingDist y c ≤ t
  · exact (bdd_mem_and_hammingDist_le h).2
  · push Not at h
    rw [bdd_eq_self_of_forall_gt h, hammingDist_self]
    exact Nat.zero_le t

end BddFlipBound

section GeneralGPCIBDD

variable {N M n : ℕ}

/-- Zero-syndrome stopping predicate for a `GeneralizedProductCode`: holds when every check node
$j \in \mathrm{Fin}\,M$ restricts `y` to a valid codeword of `G.componentCode`. -/
def gpcAllValid (G : GeneralizedProductCode N M n) (y : Fin N → ZMod 2) : Prop :=
  ∀ j : Fin M, (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode

/-- Defining equation for `gpcAllValid`. -/
theorem gpcAllValid_def (G : GeneralizedProductCode N M n) (y : Fin N → ZMod 2) :
    gpcAllValid G y = ∀ j : Fin M, (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode := rfl

/-- Having zero syndrome at every check node (`gpcAllValid G y`) is equivalent to global codeword
membership `y ∈ G.code`. -/
@[simp, grind =]
theorem gpcAllValid_iff_mem_code {G : GeneralizedProductCode N M n} {y : Fin N → ZMod 2} :
    gpcAllValid G y ↔ y ∈ G.code := Iff.rfl

/-- Classical decidability instance for `gpcAllValid`. -/
noncomputable instance instDecidableGpcAllValid (G : GeneralizedProductCode N M n)
    (y : Fin N → ZMod 2) : Decidable (gpcAllValid G y) :=
  Classical.propDecidable _

/-- Sequential single-check-node BDD update on a `GeneralizedProductCode`: extracts the $j$-th
check-node word $\kappa \mapsto y_{\phi_{\mathrm{cv}}(j, \kappa)}$, decodes it with
`bdd (G.componentCode : Set _) t`, and writes the decoded bits back to the incident variable nodes
`G.phiCV j κ` while leaving all other variable nodes unchanged. -/
noncomputable def gpcIbddCNStep (G : GeneralizedProductCode N M n) (t : ℕ) (j : Fin M)
    (y : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  let w := bdd (G.componentCode : Set (Fin n → ZMod 2)) t (fun κ ↦ y (G.phiCV j κ))
  fun v ↦ if h : ∃ κ : Fin n, G.phiCV j κ = v then w h.choose else y v

/-- Defining equation for `gpcIbddCNStep`. -/
theorem gpcIbddCNStep_def (G : GeneralizedProductCode N M n) (t : ℕ) (j : Fin M)
    (y : Fin N → ZMod 2) :
    gpcIbddCNStep G t j y =
      let w := bdd (G.componentCode : Set (Fin n → ZMod 2)) t (fun κ ↦ y (G.phiCV j κ))
      fun v ↦ if h : ∃ κ : Fin n, G.phiCV j κ = v then w h.choose else y v := rfl

/-- Evaluating `gpcIbddCNStep G t j y` at an incident variable node `G.phiCV j κ` returns the
$\kappa$-th bit of the BDD-decoded $j$-th check-node word. -/
@[simp, grind =]
theorem gpcIbddCNStep_phiCV (G : GeneralizedProductCode N M n) (t : ℕ) (j : Fin M)
    (y : Fin N → ZMod 2) (κ : Fin n) :
    gpcIbddCNStep G t j y (G.phiCV j κ) =
      bdd (G.componentCode : Set (Fin n → ZMod 2)) t (fun κ' ↦ y (G.phiCV j κ')) κ := by
  have hex : ∃ κ' : Fin n, G.phiCV j κ' = G.phiCV j κ := ⟨κ, rfl⟩
  rw [gpcIbddCNStep_def]
  simp only [hex, ↓reduceDIte, G.phiCV_injective j hex.choose_spec]

/-- Partner check-node incidence update: after decoding check node $j$, the `G.partnerSlot j κ`-th
coordinate of the partner check node `G.phiCC j κ` reflects the updated bit at `G.phiCV j κ`. -/
theorem gpcIbddCNStep_phiCC_partnerSlot (G : GeneralizedProductCode N M n) (t : ℕ) (j : Fin M)
    (y : Fin N → ZMod 2) (κ : Fin n) :
    gpcIbddCNStep G t j y (G.phiCV (G.phiCC j κ) (G.partnerSlot j κ)) =
      bdd (G.componentCode : Set (Fin n → ZMod 2)) t (fun κ' ↦ y (G.phiCV j κ')) κ := by
  rw [G.phiCV_phiCC, gpcIbddCNStep_phiCV]

/-- Outside `Set.range (G.phiCV j)`, `gpcIbddCNStep G t j y` leaves `y` unchanged. -/
theorem gpcIbddCNStep_of_not_mem_range (G : GeneralizedProductCode N M n) (t : ℕ) (j : Fin M)
    (y : Fin N → ZMod 2) {v : Fin N} (hv : v ∉ Set.range (G.phiCV j)) :
    gpcIbddCNStep G t j y v = y v := by
  have hne : ¬ ∃ κ : Fin n, G.phiCV j κ = v := hv
  rw [gpcIbddCNStep_def]
  simp only [hne, ↓reduceDIte]

/-- Pointwise form of `gpcIbddCNStep_of_not_mem_range` when `∀ κ, G.phiCV j κ ≠ v`. -/
theorem gpcIbddCNStep_of_forall_ne (G : GeneralizedProductCode N M n) (t : ℕ) (j : Fin M)
    (y : Fin N → ZMod 2) {v : Fin N} (hv : ∀ κ : Fin n, G.phiCV j κ ≠ v) :
    gpcIbddCNStep G t j y v = y v :=
  gpcIbddCNStep_of_not_mem_range G t j y fun ⟨κ, hκ⟩ ↦ hv κ hκ

/-- The global Hamming distance between `y` and `gpcIbddCNStep G t j y` equals the local Hamming
distance between the $j$-th check-node word and its BDD output. -/
theorem hammingDist_gpcIbddCNStep_eq (G : GeneralizedProductCode N M n) (t : ℕ) (j : Fin M)
    (y : Fin N → ZMod 2) :
    hammingDist y (gpcIbddCNStep G t j y) =
      hammingDist (fun κ ↦ y (G.phiCV j κ))
        (bdd (G.componentCode : Set (Fin n → ZMod 2)) t (fun κ ↦ y (G.phiCV j κ))) := by
  let w := bdd (G.componentCode : Set (Fin n → ZMod 2)) t (fun κ ↦ y (G.phiCV j κ))
  let e : Fin n ↪ Fin N := ⟨G.phiCV j, G.phiCV_injective j⟩
  have hset :
      (Finset.univ.filter fun v : Fin N ↦ y v ≠ gpcIbddCNStep G t j y v) =
        (Finset.univ.filter fun κ : Fin n ↦ y (G.phiCV j κ) ≠ w κ).map e := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hv
      by_cases hmem : v ∈ Set.range (G.phiCV j)
      · obtain ⟨κ, rfl⟩ := hmem
        refine ⟨κ, ?_, rfl⟩
        simpa only [gpcIbddCNStep_phiCV, w] using hv
      · exfalso
        exact hv (gpcIbddCNStep_of_not_mem_range G t j y hmem).symm
    · rintro ⟨κ, hκ, rfl⟩
      change y (G.phiCV j κ) ≠ gpcIbddCNStep G t j y (G.phiCV j κ)
      rwa [gpcIbddCNStep_phiCV]
  change (Finset.univ.filter fun v : Fin N ↦ y v ≠ gpcIbddCNStep G t j y v).card =
    (Finset.univ.filter fun κ : Fin n ↦ y (G.phiCV j κ) ≠ w κ).card
  rw [hset, Finset.card_map]

/-- At each single-check-node BDD step on a `GeneralizedProductCode`, at most $t$ variable-node bits
are flipped. -/
theorem hammingDist_gpcIbddCNStep_le (G : GeneralizedProductCode N M n) (t : ℕ) (j : Fin M)
    (y : Fin N → ZMod 2) :
    hammingDist y (gpcIbddCNStep G t j y) ≤ t := by
  rw [hammingDist_gpcIbddCNStep_eq]
  exact hammingDist_bdd_le _ t _

/-- If $2t + 1 \le d_{\mathrm{min}}$ and check node $j$ already carries a valid component codeword
(zero syndrome), then `gpcIbddCNStep G t j y = y`. -/
theorem gpcIbddCNStep_eq_self_of_cn_valid {G : GeneralizedProductCode N M n} {t : ℕ}
    (hd : 2 * t + 1 ≤ (G.componentCode : Set (Fin n → ZMod 2)).hammingMinDist)
    {j : Fin M} {y : Fin N → ZMod 2}
    (hj : (fun κ ↦ y (G.phiCV j κ)) ∈ G.componentCode) :
    gpcIbddCNStep G t j y = y := by
  ext v
  by_cases hmem : v ∈ Set.range (G.phiCV j)
  · obtain ⟨κ, rfl⟩ := hmem
    rw [gpcIbddCNStep_phiCV, bdd_eq_self_of_mem hd hj]
  · exact gpcIbddCNStep_of_not_mem_range G t j y hmem

/-- When $2t + 1 \le d_{\mathrm{min}}$, every valid GPC codeword `y ∈ G.code` is fixed by each
single-check-node update `gpcIbddCNStep G t j`. -/
theorem gpcIbddCNStep_eq_self_of_mem_code {G : GeneralizedProductCode N M n} {t : ℕ}
    (hd : 2 * t + 1 ≤ (G.componentCode : Set (Fin n → ZMod 2)).hammingMinDist)
    (j : Fin M) {y : Fin N → ZMod 2} (hy : y ∈ G.code) :
    gpcIbddCNStep G t j y = y :=
  gpcIbddCNStep_eq_self_of_cn_valid hd (GeneralizedProductCode.mem_code_iff.mp hy j)

/-- One full sequential iBDD sweep over all $M$ check nodes `0, 1, ..., M - 1` of a block
`GeneralizedProductCode`. -/
noncomputable def gpcIbddSweep (G : GeneralizedProductCode N M n) (t : ℕ)
    (y : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  (List.finRange M).foldl (fun acc j ↦ gpcIbddCNStep G t j acc) y

/-- Defining equation for `gpcIbddSweep`. -/
theorem gpcIbddSweep_def (G : GeneralizedProductCode N M n) (t : ℕ) (y : Fin N → ZMod 2) :
    gpcIbddSweep G t y = (List.finRange M).foldl (fun acc j ↦ gpcIbddCNStep G t j acc) y := rfl

private theorem foldl_gpcIbddCNStep_hammingDist_le (G : GeneralizedProductCode N M n) (t : ℕ)
    (js : List (Fin M)) (y : Fin N → ZMod 2) :
    hammingDist y (js.foldl (fun acc j ↦ gpcIbddCNStep G t j acc) y) ≤ js.length * t := by
  induction js generalizing y with
  | nil =>
    simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.length_cons]
    calc
      hammingDist y (js.foldl (fun acc j' ↦ gpcIbddCNStep G t j' acc) (gpcIbddCNStep G t j y))
        ≤ hammingDist y (gpcIbddCNStep G t j y) +
            hammingDist (gpcIbddCNStep G t j y)
              (js.foldl (fun acc j' ↦ gpcIbddCNStep G t j' acc) (gpcIbddCNStep G t j y)) :=
          hammingDist_triangle y _ _
      _ ≤ t + js.length * t :=
          Nat.add_le_add (hammingDist_gpcIbddCNStep_le G t j y) (ih (gpcIbddCNStep G t j y))
      _ = (js.length + 1) * t := by ring

/-- Across one full $M$-check-node sweep `gpcIbddSweep`, the total Hamming distance between input
and output words is at most $M \cdot t$. -/
theorem hammingDist_gpcIbddSweep_le (G : GeneralizedProductCode N M n) (t : ℕ)
    (y : Fin N → ZMod 2) :
    hammingDist y (gpcIbddSweep G t y) ≤ M * t := by
  rw [gpcIbddSweep_def]
  simpa using foldl_gpcIbddCNStep_hammingDist_le G t (List.finRange M) y

private theorem foldl_gpcIbddCNStep_eq_self_of_mem_code {G : GeneralizedProductCode N M n} {t : ℕ}
    (hd : 2 * t + 1 ≤ (G.componentCode : Set (Fin n → ZMod 2)).hammingMinDist)
    (js : List (Fin M)) {y : Fin N → ZMod 2} (hy : y ∈ G.code) :
    js.foldl (fun acc j ↦ gpcIbddCNStep G t j acc) y = y := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons, gpcIbddCNStep_eq_self_of_mem_code hd j hy, ih]

/-- When $2t + 1 \le d_{\mathrm{min}}$, every valid GPC codeword `y ∈ G.code` is fixed by the
sequential sweep `gpcIbddSweep G t`. -/
theorem gpcIbddSweep_eq_self_of_mem_code {G : GeneralizedProductCode N M n} {t : ℕ}
    (hd : 2 * t + 1 ≤ (G.componentCode : Set (Fin n → ZMod 2)).hammingMinDist)
    {y : Fin N → ZMod 2} (hy : y ∈ G.code) :
    gpcIbddSweep G t y = y := by
  rw [gpcIbddSweep_def]
  exact foldl_gpcIbddCNStep_eq_self_of_mem_code hd (List.finRange M) hy

/-- Iterative Bounded Distance Decoding on a block `GeneralizedProductCode` for up to $L$
iterations with early stopping: each iteration performs one sequential check-node pass
`gpcIbddSweep G t` and terminates immediately if `gpcAllValid G` holds (all syndromes zero). -/
noncomputable def gpcIbdd (G : GeneralizedProductCode N M n) (t : ℕ) :
    ℕ → (Fin N → ZMod 2) → (Fin N → ZMod 2)
  | 0, y => y
  | L + 1, y =>
    let y' := gpcIbddSweep G t y
    if gpcAllValid G y' then y' else gpcIbdd G t L y'

@[simp, grind =]
theorem gpcIbdd_zero (G : GeneralizedProductCode N M n) (t : ℕ) (y : Fin N → ZMod 2) :
    gpcIbdd G t 0 y = y := rfl

theorem gpcIbdd_succ (G : GeneralizedProductCode N M n) (t L : ℕ) (y : Fin N → ZMod 2) :
    gpcIbdd G t (L + 1) y =
      let y' := gpcIbddSweep G t y
      if gpcAllValid G y' then y' else gpcIbdd G t L y' := rfl

/-- Early-stopping property of `gpcIbdd`: if one sweep `gpcIbddSweep G t y` produces a valid GPC
codeword in `G.code`, `gpcIbdd G t (L + 1) y` returns it immediately without running further
iterations. -/
theorem gpcIbdd_succ_of_mem_code {G : GeneralizedProductCode N M n} {t : ℕ} (L : ℕ)
    {y : Fin N → ZMod 2} (hy' : gpcIbddSweep G t y ∈ G.code) :
    gpcIbdd G t (L + 1) y = gpcIbddSweep G t y := by
  have hvalid : gpcAllValid G (gpcIbddSweep G t y) := gpcAllValid_iff_mem_code.mpr hy'
  rw [gpcIbdd_succ]
  simp only [hvalid, ↓reduceIte]

/-- **GPC iBDD fixed-point theorem on valid codewords**: when $2t + 1 \le d_{\mathrm{min}}$, every
valid codeword `y ∈ G.code` is fixed by `gpcIbdd G t L` for any maximum iteration count $L$. -/
theorem gpcIbdd_eq_self_of_mem_code {G : GeneralizedProductCode N M n} {t : ℕ}
    (hd : 2 * t + 1 ≤ (G.componentCode : Set (Fin n → ZMod 2)).hammingMinDist) (L : ℕ)
    {y : Fin N → ZMod 2} (hy : y ∈ G.code) :
    gpcIbdd G t L y = y := by
  cases L with
  | zero => rfl
  | succ L =>
    have hsweep : gpcIbddSweep G t y = y := gpcIbddSweep_eq_self_of_mem_code hd hy
    rw [gpcIbdd_succ_of_mem_code L (hsweep.symm ▸ hy), hsweep]

end GeneralGPCIBDD

section ProductCodeIBDD

variable {n : ℕ}

/-- One row-decoding half-iteration of iBDD on an $n \times n$ Product Code array: applies
`bdd C t` independently to each row check node. -/
noncomputable def ibddRowSweep (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun p ↦ bdd C t (fun j ↦ y (p.1, j)) p.2

/-- Defining equation for `ibddRowSweep`. -/
theorem ibddRowSweep_def (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) :
    ibddRowSweep C t y = fun p ↦ bdd C t (fun j ↦ y (p.1, j)) p.2 := rfl

@[simp, grind =]
theorem ibddRowSweep_apply (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) (p : Fin n × Fin n) :
    ibddRowSweep C t y p = bdd C t (fun j ↦ y (p.1, j)) p.2 := rfl

/-- One column-decoding half-iteration of iBDD on an $n \times n$ Product Code array: applies
`bdd C t` independently to each column check node. -/
noncomputable def ibddColSweep (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  fun p ↦ bdd C t (fun i ↦ y (i, p.2)) p.1

/-- Defining equation for `ibddColSweep`. -/
theorem ibddColSweep_def (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) :
    ibddColSweep C t y = fun p ↦ bdd C t (fun i ↦ y (i, p.2)) p.1 := rfl

@[simp, grind =]
theorem ibddColSweep_apply (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) (p : Fin n × Fin n) :
    ibddColSweep C t y p = bdd C t (fun i ↦ y (i, p.2)) p.1 := rfl

/-- One full iteration of block iBDD on a 2D Product Code consists of decoding all row check nodes
followed by all column check nodes. -/
noncomputable def ibddStep (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) : Fin n × Fin n → ZMod 2 :=
  ibddColSweep C t (ibddRowSweep C t y)

/-- Defining equation for `ibddStep`. -/
theorem ibddStep_def (C : Set (Fin n → ZMod 2)) (t : ℕ)
    (y : Fin n × Fin n → ZMod 2) :
    ibddStep C t y = ibddColSweep C t (ibddRowSweep C t y) := rfl

/-- Execution of $L$ iterations of block iBDD on a 2D Product Code. -/
noncomputable def ibddRun (C : Set (Fin n → ZMod 2)) (t : ℕ) :
    ℕ → (Fin n × Fin n → ZMod 2) → (Fin n × Fin n → ZMod 2)
  | 0, y => y
  | L + 1, y => ibddRun C t L (ibddStep C t y)

@[simp, grind =]
theorem ibddRun_zero (C : Set (Fin n → ZMod 2)) (t : ℕ) (y : Fin n × Fin n → ZMod 2) :
    ibddRun C t 0 y = y := rfl

@[simp, grind =]
theorem ibddRun_succ (C : Set (Fin n → ZMod 2)) (t L : ℕ) (y : Fin n × Fin n → ZMod 2) :
    ibddRun C t (L + 1) y = ibddRun C t L (ibddStep C t y) := rfl

/-- When $2t + 1 \le d_{\mathrm{min}}(C)$, any valid Product Code codeword $x \in \mathrm{PC}(C)$
has all zero row syndromes and is fixed by `ibddRowSweep`. -/
theorem ibddRowSweep_eq_self_of_mem_productCode {C : LinearCode (ZMod 2) (Fin n)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C) :
    ibddRowSweep (C : Set (Fin n → ZMod 2)) t x = x := by
  ext ⟨i, j⟩
  rw [ibddRowSweep_apply, bdd_eq_self_of_mem hd ((mem_productCode_iff.mp hx).1 i)]

/-- When $2t + 1 \le d_{\mathrm{min}}(C)$, any valid Product Code codeword $x \in \mathrm{PC}(C)$
has all zero column syndromes and is fixed by `ibddColSweep`. -/
theorem ibddColSweep_eq_self_of_mem_productCode {C : LinearCode (ZMod 2) (Fin n)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C) :
    ibddColSweep (C : Set (Fin n → ZMod 2)) t x = x := by
  ext ⟨i, j⟩
  rw [ibddColSweep_apply, bdd_eq_self_of_mem hd ((mem_productCode_iff.mp hx).2 j)]

/-- **2D Product Code iBDD fixed-point theorem**: when $2t + 1 \le d_{\mathrm{min}}(C)$, every
valid Product Code codeword $x \in \mathrm{productCode}(C)$ is a fixed point of `ibddStep`. -/
theorem ibddStep_eq_self_of_mem_productCode {C : LinearCode (ZMod 2) (Fin n)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C) :
    ibddStep (C : Set (Fin n → ZMod 2)) t x = x := by
  rw [ibddStep_def, ibddRowSweep_eq_self_of_mem_productCode hd hx,
    ibddColSweep_eq_self_of_mem_productCode hd hx]

/-- When $2t + 1 \le d_{\mathrm{min}}(C)$, every valid Product Code codeword
$x \in \mathrm{productCode}(C)$ is fixed by `ibddRun` for any number of iterations $L$. -/
theorem ibddRun_eq_self_of_mem_productCode {C : LinearCode (ZMod 2) (Fin n)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist) (L : ℕ)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C) :
    ibddRun (C : Set (Fin n → ZMod 2)) t L x = x := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [ibddRun_succ, ibddStep_eq_self_of_mem_productCode hd hx, ih]

private noncomputable def pcCNStepNat (C : LinearCode (ZMod 2) (Fin n)) (t k : ℕ)
    (y : Fin (n * n) → ZMod 2) : Fin (n * n) → ZMod 2 :=
  if hk : k < 2 * n then gpcIbddCNStep (pcGeneralizedProductCode C) t ⟨k, hk⟩ y else y

private theorem gpcIbddCNStep_pc_row (C : LinearCode (ZMod 2) (Fin n)) (t : ℕ)
    {k : ℕ} (hk : k < n) (y : Fin (n * n) → ZMod 2) (r c : Fin n) :
    pcCNStepNat C t k y (finProdFinEquiv (r, c)) =
      if r.1 = k then
        bdd (C : Set (Fin n → ZMod 2)) t (fun κ ↦ y (finProdFinEquiv (⟨k, hk⟩, κ))) c
      else
        y (finProdFinEquiv (r, c)) := by
  have hk2 : k < 2 * n := by omega
  simp only [pcCNStepNat, hk2, ↓reduceDIte]
  by_cases hrk : r.1 = k
  · have hr : r = ⟨k, hk⟩ := Fin.ext hrk
    subst hr
    have hphi :
        (pcGeneralizedProductCode C).phiCV ⟨k, hk2⟩ c = finProdFinEquiv (⟨k, hk⟩, c) := by
      simp only [pcGeneralizedProductCode_phiCV, hk, ↓reduceDIte]
    have hword :
        (fun κ' ↦ y ((pcGeneralizedProductCode C).phiCV ⟨k, hk2⟩ κ')) =
          fun κ' ↦ y (finProdFinEquiv (⟨k, hk⟩, κ')) := by
      ext κ'
      simp only [pcGeneralizedProductCode_phiCV, hk, ↓reduceDIte]
    simp only [↓reduceIte]
    rw [← hphi, gpcIbddCNStep_phiCV, pcGeneralizedProductCode_componentCode, hword]
  · simp only [hrk, ↓reduceIte]
    apply gpcIbddCNStep_of_forall_ne
    intro κ heq
    simp only [pcGeneralizedProductCode_phiCV, hk, ↓reduceDIte] at heq
    have hinj := (Prod.mk.inj (finProdFinEquiv.injective heq)).1
    exact hrk (congrArg Fin.val hinj).symm

private theorem gpcIbddCNStep_pc_col (C : LinearCode (ZMod 2) (Fin n)) (t : ℕ)
    {k : ℕ} (hk : k < n) (y : Fin (n * n) → ZMod 2) (r c : Fin n) :
    pcCNStepNat C t (n + k) y (finProdFinEquiv (r, c)) =
      if c.1 = k then
        bdd (C : Set (Fin n → ZMod 2)) t (fun κ ↦ y (finProdFinEquiv (κ, ⟨k, hk⟩))) r
      else
        y (finProdFinEquiv (r, c)) := by
  have hk2 : n + k < 2 * n := by omega
  have hj : ¬ n + k < n := by omega
  have hsub : (⟨n + k - n, by omega⟩ : Fin n) = ⟨k, hk⟩ :=
    Fin.ext (Nat.add_sub_cancel_left n k)
  simp only [pcCNStepNat, hk2, ↓reduceDIte]
  by_cases hck : c.1 = k
  · have hc : c = ⟨k, hk⟩ := Fin.ext hck
    subst hc
    have hphi :
        (pcGeneralizedProductCode C).phiCV ⟨n + k, hk2⟩ r = finProdFinEquiv (r, ⟨k, hk⟩) := by
      simp only [pcGeneralizedProductCode_phiCV, hj, ↓reduceDIte, hsub]
    have hword :
        (fun κ' ↦ y ((pcGeneralizedProductCode C).phiCV ⟨n + k, hk2⟩ κ')) =
          fun κ' ↦ y (finProdFinEquiv (κ', ⟨k, hk⟩)) := by
      ext κ'
      simp only [pcGeneralizedProductCode_phiCV, hj, ↓reduceDIte, hsub]
    simp only [↓reduceIte]
    rw [← hphi, gpcIbddCNStep_phiCV, pcGeneralizedProductCode_componentCode, hword]
  · simp only [hck, ↓reduceIte]
    apply gpcIbddCNStep_of_forall_ne
    intro κ heq
    simp only [pcGeneralizedProductCode_phiCV, hj, ↓reduceDIte, hsub] at heq
    have hinj := (Prod.mk.inj (finProdFinEquiv.injective heq)).2
    exact hck (congrArg Fin.val hinj).symm

private theorem foldl_pcCNStepNat_rows (C : LinearCode (ZMod 2) (Fin n)) (t : ℕ)
    {m : ℕ} (hm : m ≤ n) (y : Fin (n * n) → ZMod 2) (r c : Fin n) :
    (List.range m).foldl (fun acc k ↦ pcCNStepNat C t k acc) y (finProdFinEquiv (r, c)) =
      if r.1 < m then
        ibddRowSweep (C : Set (Fin n → ZMod 2)) t (y ∘ finProdFinEquiv) (r, c)
      else
        y (finProdFinEquiv (r, c)) := by
  induction m generalizing r c with
  | zero =>
    simp
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    have hm_le : m ≤ n := hm_lt.le
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      gpcIbddCNStep_pc_row C t hm_lt _ r c]
    by_cases hrm : r.1 = m
    · have hm_succ : m < m + 1 := Nat.lt_succ_self m
      have hr_eq : (⟨m, hm_lt⟩ : Fin n) = r := Fin.ext hrm.symm
      have hprev :
          (fun κ ↦
              (List.range m).foldl (fun acc k ↦ pcCNStepNat C t k acc) y
                (finProdFinEquiv (⟨m, hm_lt⟩, κ))) =
            fun κ ↦ y (finProdFinEquiv (r, κ)) := by
        ext κ
        rw [ih hm_le ⟨m, hm_lt⟩ κ]
        simp only [lt_irrefl, ↓reduceIte, hr_eq]
      simp only [hrm, hm_succ, ↓reduceIte, hprev, ibddRowSweep_apply]
      rfl
    · simp only [hrm, ↓reduceIte]
      rw [ih hm_le r c]
      have hiff : (r.1 < m) ↔ (r.1 < m + 1) := by omega
      by_cases hlt : r.1 < m
      · have hlt' : r.1 < m + 1 := hiff.mp hlt
        simp only [hlt, hlt', ↓reduceIte]
      · have hlt' : ¬ r.1 < m + 1 := mt hiff.mpr hlt
        simp only [hlt, hlt', ↓reduceIte]

private theorem foldl_pcCNStepNat_cols (C : LinearCode (ZMod 2) (Fin n)) (t : ℕ)
    {m : ℕ} (hm : m ≤ n) (z : Fin (n * n) → ZMod 2) (r c : Fin n) :
    (List.range m).foldl (fun acc k ↦ pcCNStepNat C t (n + k) acc) z (finProdFinEquiv (r, c)) =
      if c.1 < m then
        ibddColSweep (C : Set (Fin n → ZMod 2)) t (z ∘ finProdFinEquiv) (r, c)
      else
        z (finProdFinEquiv (r, c)) := by
  induction m generalizing r c with
  | zero =>
    simp
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    have hm_le : m ≤ n := hm_lt.le
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      gpcIbddCNStep_pc_col C t hm_lt _ r c]
    by_cases hcm : c.1 = m
    · have hm_succ : m < m + 1 := Nat.lt_succ_self m
      have hc_eq : (⟨m, hm_lt⟩ : Fin n) = c := Fin.ext hcm.symm
      have hprev :
          (fun κ ↦
              (List.range m).foldl (fun acc k ↦ pcCNStepNat C t (n + k) acc) z
                (finProdFinEquiv (κ, ⟨m, hm_lt⟩))) =
            fun κ ↦ z (finProdFinEquiv (κ, c)) := by
        ext κ
        rw [ih hm_le κ ⟨m, hm_lt⟩]
        simp only [lt_irrefl, ↓reduceIte, hc_eq]
      simp only [hcm, hm_succ, ↓reduceIte, hprev, ibddColSweep_apply]
      rfl
    · simp only [hcm, ↓reduceIte]
      rw [ih hm_le r c]
      have hiff : (c.1 < m) ↔ (c.1 < m + 1) := by omega
      by_cases hlt : c.1 < m
      · have hlt' : c.1 < m + 1 := hiff.mp hlt
        simp only [hlt, hlt', ↓reduceIte]
      · have hlt' : ¬ c.1 < m + 1 := mt hiff.mpr hlt
        simp only [hlt, hlt', ↓reduceIte]

private theorem map_val_finRange (M : ℕ) :
    (List.finRange M).map Fin.val = List.range M := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp

/-- **Equivalence of sequential GPC iBDD and 2D Product Code iBDD**: on
`pcGeneralizedProductCode C` ($N = n^2$ variable nodes, $M = 2n$ check nodes), one sequential pass
`gpcIbddSweep` over the $n$ pairwise-disjoint row check nodes followed by the $n$ pairwise-disjoint
column check nodes agrees via `finProdFinEquiv` with `ibddStep (C : Set _) t`. -/
theorem gpcIbddSweep_pcGeneralizedProductCode_comp_finProdFinEquiv
    (C : LinearCode (ZMod 2) (Fin n)) (t : ℕ) (y : Fin (n * n) → ZMod 2) :
    gpcIbddSweep (pcGeneralizedProductCode C) t y ∘ finProdFinEquiv =
      ibddStep (C : Set (Fin n → ZMod 2)) t (y ∘ finProdFinEquiv) := by
  have hmap :
      (List.finRange (2 * n)).foldl
          (fun acc j ↦ gpcIbddCNStep (pcGeneralizedProductCode C) t j acc) y =
        ((List.finRange (2 * n)).map Fin.val).foldl (fun acc k ↦ pcCNStepNat C t k acc) y := by
    rw [List.foldl_map]
    congr 1
    ext acc j v
    simp only [pcCNStepNat, j.2, ↓reduceDIte]
  have hfold :
      gpcIbddSweep (pcGeneralizedProductCode C) t y =
        (List.range n).foldl (fun acc k ↦ pcCNStepNat C t (n + k) acc)
          ((List.range n).foldl (fun acc k ↦ pcCNStepNat C t k acc) y) := by
    rw [gpcIbddSweep_def, hmap, map_val_finRange (2 * n), two_mul,
      List.range_add, List.foldl_append, List.foldl_map]
  let yRow := (List.range n).foldl (fun acc k ↦ pcCNStepNat C t k acc) y
  have hyRow : yRow ∘ finProdFinEquiv = ibddRowSweep (C : Set (Fin n → ZMod 2)) t
      (y ∘ finProdFinEquiv) := by
    ext ⟨r, c⟩
    simpa only [Function.comp_apply, r.2, ↓reduceIte] using foldl_pcCNStepNat_rows C t le_rfl y r c
  ext ⟨r, c⟩
  simp only [Function.comp_apply, hfold]
  rw [foldl_pcCNStepNat_cols C t le_rfl yRow r c]
  simp only [c.2, ↓reduceIte, hyRow, ibddStep_def]

/-- Flattened counterpart of `gpcIbddSweep_pcGeneralizedProductCode_comp_finProdFinEquiv`:
applying `gpcIbddSweep` to a flattened 2D array `x ∘ finProdFinEquiv.symm` produces the flattened
`ibddStep` output `ibddStep (C : Set _) t x ∘ finProdFinEquiv.symm`. -/
theorem gpcIbddSweep_pcGeneralizedProductCode (C : LinearCode (ZMod 2) (Fin n)) (t : ℕ)
    (x : Fin n × Fin n → ZMod 2) :
    gpcIbddSweep (pcGeneralizedProductCode C) t (x ∘ finProdFinEquiv.symm) =
      ibddStep (C : Set (Fin n → ZMod 2)) t x ∘ finProdFinEquiv.symm := by
  have hcomp : (x ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = x := by
    ext p
    simp
  have h := gpcIbddSweep_pcGeneralizedProductCode_comp_finProdFinEquiv C t
    (x ∘ finProdFinEquiv.symm)
  rw [hcomp] at h
  ext v
  have hv := congrFun h (finProdFinEquiv.symm v)
  rw [Function.comp_apply, finProdFinEquiv.apply_symm_apply] at hv
  exact hv

/-- When $2t + 1 \le d_{\mathrm{min}}(C)$, $L$-iteration `gpcIbdd` (with early stopping upon zero
syndromes) on `pcGeneralizedProductCode C` produces the exact same output along `finProdFinEquiv`
as `ibddRun (C : Set _) t L`. -/
theorem gpcIbdd_pcGeneralizedProductCode_comp_finProdFinEquiv
    {C : LinearCode (ZMod 2) (Fin n)} {t : ℕ}
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist) (L : ℕ)
    (y : Fin (n * n) → ZMod 2) :
    gpcIbdd (pcGeneralizedProductCode C) t L y ∘ finProdFinEquiv =
      ibddRun (C : Set (Fin n → ZMod 2)) t L (y ∘ finProdFinEquiv) := by
  induction L generalizing y with
  | zero => rfl
  | succ L ih =>
    have hy' :
        gpcIbddSweep (pcGeneralizedProductCode C) t y ∘ finProdFinEquiv =
          ibddStep (C : Set (Fin n → ZMod 2)) t (y ∘ finProdFinEquiv) :=
      gpcIbddSweep_pcGeneralizedProductCode_comp_finProdFinEquiv C t y
    rw [gpcIbdd_succ, ibddRun_succ]
    dsimp only
    by_cases hvalid : gpcAllValid (pcGeneralizedProductCode C)
        (gpcIbddSweep (pcGeneralizedProductCode C) t y)
    · simp only [hvalid, ↓reduceIte]
      have hmem : ibddStep (C : Set (Fin n → ZMod 2)) t (y ∘ finProdFinEquiv) ∈ productCode C :=
        hy' ▸ mem_pcGeneralizedProductCode_iff.mp (gpcAllValid_iff_mem_code.mp hvalid)
      rw [hy', ibddRun_eq_self_of_mem_productCode hd L hmem]
    · simp only [hvalid, ↓reduceIte, ← hy']
      exact ih (gpcIbddSweep (pcGeneralizedProductCode C) t y)

end ProductCodeIBDD

section WindowedIBDDAndMemory

/-- Starting check-node index $i_s = 1 + s \cdot \omega$ of the sliding decoding window after $s$
window shifts of step size $\omega$ in windowed decoding of spatially coupled GPCs. -/
def windowStartIndex (ω s : ℕ) : ℕ :=
  1 + s * ω

/-- Defining equation for `windowStartIndex`. -/
theorem windowStartIndex_def (ω s : ℕ) : windowStartIndex ω s = 1 + s * ω := rfl

@[simp, grind =]
theorem windowStartIndex_zero (ω : ℕ) : windowStartIndex ω 0 = 1 := by
  simp [windowStartIndex_def]

@[simp, grind =]
theorem windowStartIndex_succ (ω s : ℕ) :
    windowStartIndex ω (s + 1) = windowStartIndex ω s + ω := by
  rw [windowStartIndex_def, windowStartIndex_def]
  ring

/-- The set of active check-node indices $\{i_s, i_s + 1, \ldots, i_s + W - 1\}$ in the $s$-th
decoding window of width $W$. -/
def activeWindowCNs (ω W s : ℕ) : Finset ℕ :=
  Finset.Ico (windowStartIndex ω s) (windowStartIndex ω s + W)

/-- Defining equation for `activeWindowCNs`. -/
theorem activeWindowCNs_def (ω W s : ℕ) :
    activeWindowCNs ω W s = Finset.Ico (windowStartIndex ω s) (windowStartIndex ω s + W) := rfl

/-- Each decoding window of width $W$ contains $W$ check nodes. -/
@[simp, grind =]
theorem card_activeWindowCNs (ω W s : ℕ) :
    (activeWindowCNs ω W s).card = W := by
  simp [activeWindowCNs_def]

/-- Total memory $M_{\mathrm{iBDD}} = N + btM$ (in bits) required by syndrome-domain block iBDD for
a GPC with $N$ variable nodes, $M$ check nodes, field extension degree $b$, and component
error-correcting capability $t$. -/
def ibddMemory (N b t M : ℕ) : ℕ :=
  N + b * t * M

/-- Defining equation for `ibddMemory`. -/
theorem ibddMemory_def (N b t M : ℕ) : ibddMemory N b t M = N + b * t * M := rfl

end WindowedIBDDAndMemory

/-!
### Section IV: Error-and-Erasure Decoding (EaED), Forney Decoding, and Miscorrections

Source: `content.tex` lines 187–334, `algorithms/EaED.tex`, and Section VII-A lines 799–806.
-/

section EaED

/-- Number of complementary filling-pattern pairs $J$ tested by EaED for erasure count $E$ and
design parameter $\mathcal{J}$: $J = 1$ if $E = 0$, and $J = \min\{2^{E-1}, \mathcal{J}\}$ if
$E > 0$. -/
def eaedListSize (E Jmax : ℕ) : ℕ :=
  if E = 0 then 1 else min (2 ^ (E - 1)) Jmax

/-- Defining equation for `eaedListSize`. -/
theorem eaedListSize_def (E Jmax : ℕ) :
    eaedListSize E Jmax = if E = 0 then 1 else min (2 ^ (E - 1)) Jmax := rfl

@[simp, grind =]
theorem eaedListSize_zero (Jmax : ℕ) : eaedListSize 0 Jmax = 1 := rfl

/-- When $E > 0$, `eaedListSize E Jmax` equals $\min\{2^{E-1}, \mathcal{J}\}$. -/
theorem eaedListSize_of_pos {E : ℕ} (hE : 0 < E) (Jmax : ℕ) :
    eaedListSize E Jmax = min (2 ^ (E - 1)) Jmax := by
  simp [eaedListSize_def, hE.ne']

/-- For any positive design parameter $\mathcal{J} \ge 1$, the piecewise definition
`eaedListSize E Jmax` coincides with $\max\{1, \min\{2^{E-1}, \mathcal{J}\}\}$. -/
theorem eaedListSize_eq_max_one_min {E Jmax : ℕ} (hJ : 1 ≤ Jmax) :
    eaedListSize E Jmax = max 1 (min (2 ^ (E - 1)) Jmax) := by
  have hpow : 1 ≤ 2 ^ (E - 1) := Nat.one_le_two_pow
  have hmin : 1 ≤ min (2 ^ (E - 1)) Jmax := le_min hpow hJ
  rw [max_eq_right hmin, eaedListSize_def]
  split_ifs with hE
  · subst hE
    simp [Nat.min_eq_left hJ]
  · rfl

/-- For $\mathcal{J} = 1$, `eaedListSize E 1 = 1` for every erasure count $E$. -/
@[simp, grind =]
theorem eaedListSize_one (E : ℕ) : eaedListSize E 1 = 1 := by
  rw [eaedListSize_eq_max_one_min le_rfl]
  have hpow : 1 ≤ 2 ^ (E - 1) := Nat.one_le_two_pow
  simp [Nat.min_eq_right hpow]

/-- For $\mathcal{J} \ge 1$, the number of filling-pattern pairs satisfies
$1 \le J \le \mathcal{J}$. -/
theorem eaedListSize_mem_Icc {E Jmax : ℕ} (hJ : 1 ≤ Jmax) :
    1 ≤ eaedListSize E Jmax ∧ eaedListSize E Jmax ≤ Jmax := by
  rw [eaedListSize_eq_max_one_min hJ]
  exact ⟨le_max_left _ _, max_le hJ (min_le_right _ _)⟩

variable {ι : Type*}

/-- The complementary binary filling pattern $\bm{p}^{(2)} = \bm{p}^{(1)} + \bm{1}$ over
$\mathbb{F}_2$, satisfying $\bm{p}^{(1)} + \bm{p}^{(2)} = (1, 1, \ldots, 1)$. -/
def complementPattern (p : ι → ZMod 2) : ι → ZMod 2 :=
  fun i ↦ p i + 1

/-- Defining equation for `complementPattern`. -/
theorem complementPattern_def (p : ι → ZMod 2) :
    complementPattern p = fun i ↦ p i + 1 := rfl

@[simp, grind =]
theorem complementPattern_apply (p : ι → ZMod 2) (i : ι) :
    complementPattern p i = p i + 1 := rfl

/-- A pattern and its complement sum to $1$ at every coordinate over $\mathbb{F}_2$. -/
theorem add_complementPattern (p : ι → ZMod 2) (i : ι) :
    p i + complementPattern p i = 1 := by
  rw [complementPattern_apply]
  generalize p i = a
  revert a
  decide

/-- Taking the complementary pattern is an involution. -/
@[simp, grind =]
theorem complementPattern_complementPattern (p : ι → ZMod 2) :
    complementPattern (complementPattern p) = p := by
  ext i
  rw [complementPattern_apply, complementPattern_apply]
  generalize p i = a
  revert a
  decide

/-- At every coordinate $i$, the complementary pattern differs from the original pattern. -/
theorem complementPattern_ne_self (p : ι → ZMod 2) (i : ι) :
    complementPattern p i ≠ p i := by
  rw [complementPattern_apply]
  generalize p i = a
  revert a
  decide

/-- Replacing the erased positions (`none`) of a ternary word `y : ι → Option (ZMod 2)` with the
bits of a binary filling pattern `p : ι → ZMod 2` produces the binary test pattern
$\bm{y}^{(i)} \in \mathbb{F}_2^\iota$. -/
def fillErasures (y : ι → Option (ZMod 2)) (p : ι → ZMod 2) : ι → ZMod 2 :=
  fun i ↦ (y i).getD (p i)

/-- Defining equation for `fillErasures`. -/
theorem fillErasures_def (y : ι → Option (ZMod 2)) (p : ι → ZMod 2) :
    fillErasures y p = fun i ↦ (y i).getD (p i) := rfl

@[simp, grind =]
theorem fillErasures_apply (y : ι → Option (ZMod 2)) (p : ι → ZMod 2) (i : ι) :
    fillErasures y p i = (y i).getD (p i) := rfl

/-- On a non-erased coordinate `y i = some b`, `fillErasures y p i` equals `b`. -/
theorem fillErasures_of_eq_some {y : ι → Option (ZMod 2)} {i : ι} {b : ZMod 2}
    (hy : y i = some b) (p : ι → ZMod 2) :
    fillErasures y p i = b := by
  simp [hy]

/-- On an erased coordinate `y i = none`, `fillErasures y p i` equals the filling-pattern bit
`p i`. -/
theorem fillErasures_of_eq_none {y : ι → Option (ZMod 2)} {i : ι}
    (hy : y i = none) (p : ι → ZMod 2) :
    fillErasures y p i = p i := by
  simp [hy]

variable [Fintype ι]

/-- When a ternary word has no erasures ($\mathrm{E}(\bm{y}) = 0$), any two filling patterns
produce identical binary test patterns. -/
theorem fillErasures_eq_fillErasures_of_erasureCount_eq_zero
    {y : ι → Option (ZMod 2)} (hE : erasureCount y = 0) (p₁ p₂ : ι → ZMod 2) :
    fillErasures y p₁ = fillErasures y p₂ := by
  have hempty : erasurePositions y = ∅ := Finset.card_eq_zero.mp hE
  ext i
  rcases hy : y i with _ | b
  · exfalso
    have : i ∈ erasurePositions y := mem_erasurePositions_iff.mpr hy
    simp [hempty] at this
  · simp [hy]

/-- Decomposition of the Hamming distance between a filled test pattern `fillErasures y p` and a
binary word `x` into the non-erased distance $U = \mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y},
\bm{x})$ plus the number of disagreements of `p` with `x` on the erased positions. -/
theorem hammingDist_fillErasures_eq (y : ι → Option (ZMod 2)) (p x : ι → ZMod 2) :
    hammingDist (fillErasures y p) x =
      nonErasedDist y x + ((erasurePositions y).filter fun i ↦ p i ≠ x i).card := by
  classical
  have hdisj :
      Disjoint (nonErasedErrorPositions y x)
        ((erasurePositions y).filter fun i ↦ p i ≠ x i) := by
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    exact (mem_nonErasedErrorPositions_iff.mp hi₁).1
      (mem_erasurePositions_iff.mp (Finset.mem_filter.mp hi₂).1)
  have hunion :
      (Finset.univ.filter fun i ↦ fillErasures y p i ≠ x i) =
        nonErasedErrorPositions y x ∪ (erasurePositions y).filter fun i ↦ p i ≠ x i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_nonErasedErrorPositions_iff, mem_erasurePositions_iff]
    rcases hy : y i with _ | b
    · simp [hy]
    · simp [hy]
  change (Finset.univ.filter fun i ↦ fillErasures y p i ≠ x i).card = _
  rw [hunion, Finset.card_union_of_disjoint hdisj, nonErasedDist_def]

/-- **Complementary test-pattern distance-sum identity**: for any ternary received word $\bm{y}$,
binary word $\bm{x}$, and binary filling pattern $\bm{p}$, the two complementary test patterns
$\bm{y}^{(1)} = \mathrm{fillErasures}(\bm{y}, \bm{p})$ and
$\bm{y}^{(2)} = \mathrm{fillErasures}(\bm{y}, \bm{p} + \bm{1})$ satisfy
$\mathrm{d}(\bm{y}^{(1)}, \bm{x}) + \mathrm{d}(\bm{y}^{(2)}, \bm{x}) =
2\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{x}) + \mathrm{E}(\bm{y})$. -/
theorem hammingDist_fillErasures_add_complementPattern
    (y : ι → Option (ZMod 2)) (p x : ι → ZMod 2) :
    hammingDist (fillErasures y p) x +
      hammingDist (fillErasures y (complementPattern p)) x =
        2 * nonErasedDist y x + erasureCount y := by
  classical
  rw [hammingDist_fillErasures_eq, hammingDist_fillErasures_eq]
  have hpart :
      ((erasurePositions y).filter fun i ↦ p i ≠ x i).card +
        ((erasurePositions y).filter fun i ↦ complementPattern p i ≠ x i).card =
          erasureCount y := by
    have hcomp :
        ((erasurePositions y).filter fun i ↦ complementPattern p i ≠ x i) =
          (erasurePositions y).filter fun i ↦ ¬ (p i ≠ x i) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      rw [complementPattern_apply, not_not]
      generalize p i = a
      generalize x i = b
      revert a b
      decide
    rw [hcomp, Finset.card_filter_add_card_filter_not, erasureCount_def]
  omega

/-- For any complementary filling pair $(\bm{p}, \bm{p} + \bm{1})$, at least one of the two
resulting test patterns has Hamming distance at most
$\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{x}) + \lfloor \mathrm{E}(\bm{y}) / 2 \rfloor$ to
$\bm{x}$. -/
theorem min_hammingDist_fillErasures_complementPattern_le
    (y : ι → Option (ZMod 2)) (p x : ι → ZMod 2) :
    min (hammingDist (fillErasures y p) x)
      (hammingDist (fillErasures y (complementPattern p)) x) ≤
        nonErasedDist y x + erasureCount y / 2 := by
  have hsum := hammingDist_fillErasures_add_complementPattern y p x
  omega

/-- **Single-pair EaED recovery within $2U + E \le 2t + 1$**: when
$2t + 1 \le d_{\mathrm{min}}(\mathcal{C})$, $\bm{x} \in \mathcal{C}$, and the non-erased error
count $U = \mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{x})$ and erasure count
$E = \mathrm{E}(\bm{y})$ satisfy $2U + E \le 2t + 1$, at least one test pattern in every
complementary pair $(\bm{p}, \bm{p} + \bm{1})$ decodes under `bdd C t` to $\bm{x}$. -/
theorem bdd_fillErasures_eq_or_complementPattern_eq {C : Set (ι → ZMod 2)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) {x : ι → ZMod 2} (hx : x ∈ C)
    {y : ι → Option (ZMod 2)}
    (hUE : 2 * nonErasedDist y x + erasureCount y ≤ 2 * t + 1)
    (p : ι → ZMod 2) :
    bdd C t (fillErasures y p) = x ∨
      bdd C t (fillErasures y (complementPattern p)) = x := by
  have hsum := hammingDist_fillErasures_add_complementPattern y p x
  rcases le_or_gt (hammingDist (fillErasures y p) x) t with h₁ | h₁
  · exact Or.inl (bdd_eq_of_mem_of_hammingDist_le hd hx h₁)
  · have h₂ : hammingDist (fillErasures y (complementPattern p)) x ≤ t := by omega
    exact Or.inr (bdd_eq_of_mem_of_hammingDist_le hd hx h₂)

/-- **Zero-miscorrection uniqueness of $\mathrm{argmin}_{\bm{c} \in \mathcal{C}}
\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c})$ when $2U + E < d_{\mathrm{min}}$**:
if $\bm{x} \in \mathcal{C}$ and $2\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{x}) +
\mathrm{E}(\bm{y}) < d_{\mathrm{min}}(\mathcal{C})$, then every distinct codeword
$\bm{c} \in \mathcal{C} \setminus \{\bm{x}\}$ has strictly larger non-erased distance
$\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{x}) <
\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c})$. -/
theorem nonErasedDist_lt_of_two_mul_add_erasureCount_lt {C : Set (ι → ZMod 2)}
    {x c : ι → ZMod 2} (hx : x ∈ C) (hc : c ∈ C) (hne : c ≠ x)
    {y : ι → Option (ZMod 2)}
    (hUE : 2 * nonErasedDist y x + erasureCount y < C.hammingMinDist) :
    nonErasedDist y x < nonErasedDist y c := by
  have hdmin : C.hammingMinDist ≤ hammingDist x c :=
    Set.hammingMinDist_le hx hc hne.symm
  have htri := hammingDist_le_erasureCount_add_nonErasedDist_add_nonErasedDist y x c
  omega

/-- **Impossibility of EaED recovery when $U > t$**: if the number of non-erased errors satisfies
$U = \mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{x}) > t$, then for every erasure-filling
pattern $\bm{p}$, the test pattern $\mathrm{fillErasures}(\bm{y}, \bm{p})$ has Hamming distance
$> t$ from $\bm{x}$ and `bdd C t (fillErasures y p) ≠ x`. -/
theorem bdd_fillErasures_ne_of_gt (C : Set (ι → ZMod 2)) {t : ℕ}
    {x : ι → ZMod 2} {y : ι → Option (ZMod 2)}
    (hU : t < nonErasedDist y x) (p : ι → ZMod 2) :
    bdd C t (fillErasures y p) ≠ x := by
  have hdist_gt : t < hammingDist (fillErasures y p) x := by
    rw [hammingDist_fillErasures_eq]
    omega
  by_cases hex : ∃ c ∈ C, hammingDist (fillErasures y p) c ≤ t
  · obtain ⟨_, hle⟩ := bdd_mem_and_hammingDist_le hex
    intro heq
    rw [heq] at hle
    exact hdist_gt.not_ge hle
  · push Not at hex
    rw [bdd_eq_self_of_forall_gt hex]
    intro heq
    rw [heq, hammingDist_self] at hdist_gt
    exact (Nat.not_lt_zero t) hdist_gt

/-- Idempotence of `bdd C t` when $2t + 1 \le d_{\mathrm{min}}(C)$: once a word is decoded (or
miscorrected) to a valid codeword with zero syndrome, re-applying `bdd C t` leaves it unchanged. -/
theorem bdd_idem {C : Set (ι → ZMod 2)} {t : ℕ} (hd : 2 * t + 1 ≤ C.hammingMinDist)
    (y : ι → ZMod 2) :
    bdd C t (bdd C t y) = bdd C t y := by
  by_cases hex : ∃ c ∈ C, hammingDist y c ≤ t
  · exact bdd_eq_self_of_mem hd (bdd_mem_and_hammingDist_le hex).1
  · push Not at hex
    rw [bdd_eq_self_of_forall_gt hex, bdd_eq_self_of_forall_gt hex]

/-- **Miscorrection error-increase bound**: for any code $C$, radius $t$, and words
`x, y : ι → ZMod 2`, applying `bdd C t` to `y` increases the Hamming distance to `x` by at most $t$:
$\mathrm{d}(\mathrm{BDD}(\bm{y}), \bm{x}) \le \mathrm{d}(\bm{y}, \bm{x}) + t$. -/
theorem hammingDist_bdd_le_add_t (C : Set (ι → ZMod 2)) (t : ℕ) (x y : ι → ZMod 2) :
    hammingDist (bdd C t y) x ≤ hammingDist y x + t := by
  calc
    hammingDist (bdd C t y) x
      ≤ hammingDist (bdd C t y) y + hammingDist y x := hammingDist_triangle _ y _
    _ = hammingDist y x + hammingDist y (bdd C t y) := by
        rw [hammingDist_comm (bdd C t y) y, add_comm]
    _ ≤ hammingDist y x + t := Nat.add_le_add_left (hammingDist_bdd_le C t y) _

/-- Exact $\mathbb{F}_2$ Hamming-distance identity relating $\mathrm{d}(\bm{w}, \bm{x})$ to
$\mathrm{d}(\bm{y}, \bm{x}) + \mathrm{d}(\bm{y}, \bm{w})$ minus twice the overlap of error and flip
positions. -/
theorem hammingDist_add_two_mul_overlap_eq (x y w : ι → ZMod 2) :
    hammingDist w x + 2 * (Finset.univ.filter fun i ↦ y i ≠ x i ∧ y i ≠ w i).card =
      hammingDist y x + hammingDist y w := by
  simp only [hammingDist, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize x i = a
  generalize y i = b
  generalize w i = d
  revert a b d
  decide

/-- Over $\mathbb{F}_2$, the triangle inequality $\mathrm{d}(\bm{w}, \bm{x}) \le
\mathrm{d}(\bm{y}, \bm{x}) + \mathrm{d}(\bm{y}, \bm{w})$ holds with equality if and only if every
coordinate flipped from $\bm{y}$ to $\bm{w}$ was originally equal to $\bm{x}$. -/
theorem hammingDist_eq_add_hammingDist_iff (x y w : ι → ZMod 2) :
    hammingDist w x = hammingDist y x + hammingDist y w ↔
      ∀ i : ι, y i ≠ w i → y i = x i := by
  have hident := hammingDist_add_two_mul_overlap_eq x y w
  have hzero :
      hammingDist w x = hammingDist y x + hammingDist y w ↔
        (Finset.univ.filter fun i ↦ y i ≠ x i ∧ y i ≠ w i).card = 0 := by
    omega
  rw [hzero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i hne
    by_contra hyx
    exact h (Finset.mem_univ i) ⟨hyx, hne⟩
  · intro h i _ ⟨hyx, hne⟩
    exact hyx (h i hne)

/-- Equality in the miscorrection error-increase bound $\mathrm{d}(\mathrm{BDD}(\bm{y}), \bm{x}) =
\mathrm{d}(\bm{y}, \bm{x}) + t$ holds if and only if BDD flips exactly $t$ bits and the Hamming
triangle inequality through $\bm{y}$ is tight. -/
theorem hammingDist_bdd_eq_add_t_iff (C : Set (ι → ZMod 2)) (t : ℕ) (x y : ι → ZMod 2) :
    hammingDist (bdd C t y) x = hammingDist y x + t ↔
      hammingDist y (bdd C t y) = t ∧
        hammingDist (bdd C t y) x = hammingDist y x + hammingDist y (bdd C t y) := by
  have htri : hammingDist (bdd C t y) x ≤ hammingDist y x + hammingDist y (bdd C t y) := by
    calc
      hammingDist (bdd C t y) x
        ≤ hammingDist (bdd C t y) y + hammingDist y x := hammingDist_triangle _ y _
      _ = hammingDist y x + hammingDist y (bdd C t y) := by
          rw [hammingDist_comm (bdd C t y) y, add_comm]
  have hbdd : hammingDist y (bdd C t y) ≤ t := hammingDist_bdd_le C t y
  omega

/-- Coordinate characterization of maximal $t$-bit error increase under a BDD miscorrection:
$\mathrm{d}(\mathrm{BDD}(\bm{y}), \bm{x}) = \mathrm{d}(\bm{y}, \bm{x}) + t$ holds if and only if
BDD flips $t$ coordinates and all $t$ flipped coordinates agreed with $\bm{x}$ prior to decoding. -/
theorem hammingDist_bdd_eq_add_t_iff_disjoint (C : Set (ι → ZMod 2)) (t : ℕ) (x y : ι → ZMod 2) :
    hammingDist (bdd C t y) x = hammingDist y x + t ↔
      hammingDist y (bdd C t y) = t ∧ (∀ i : ι, y i ≠ bdd C t y i → y i = x i) := by
  rw [hammingDist_bdd_eq_add_t_iff, hammingDist_eq_add_hammingDist_iff]

private theorem sum_eq_natCast_hammingNorm' (x : ι → ZMod 2) :
    ∑ i, x i = (hammingNorm x : ZMod 2) := by
  have h := dotProduct_one_eq_hammingNorm x
  simpa only [dotProduct, Pi.one_apply, mul_one] using h

/-- Over $\mathbb{F}_2$, for any three binary vectors $x, y, c : \iota \to \mathbb{F}_2$, the sum of
the three pairwise Hamming distances $\mathrm{d}(x, c) + \mathrm{d}(y, x) + \mathrm{d}(y, c)$ is
even. -/
theorem even_hammingDist_add_hammingDist_add_hammingDist (x y c : ι → ZMod 2) :
    Even (hammingDist x c + hammingDist y x + hammingDist y c) := by
  rw [← ZMod.natCast_eq_zero_iff_even (n := hammingDist x c + hammingDist y x + hammingDist y c)]
  push_cast
  simp_rw [hammingDist_eq_hammingNorm, ← sum_eq_natCast_hammingNorm']
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.neg_apply]
  generalize x i = a
  generalize y i = b
  generalize c i = d
  revert a b d
  decide

/-- **Even-code miscorrection parity theorem**: in an even binary linear code $C$ (such as an
extended BCH code), for any codewords $\bm{x}, \bm{c} \in C$ and received word $\bm{y}$, the sum
$\mathrm{d}(\bm{y}, \bm{x}) + \mathrm{d}(\bm{y}, \bm{c})$ is always even. -/
theorem even_hammingDist_add_hammingDist_of_isEven {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsEven C) {x c : ι → ZMod 2} (hx : x ∈ C) (hc : c ∈ C)
    (y : ι → ZMod 2) :
    Even (hammingDist y x + hammingDist y c) := by
  have h1 : Even (hammingDist x c) := even_hammingDist_of_isEven hC hx hc
  have h2 : Even (hammingDist x c + (hammingDist y x + hammingDist y c)) := by
    rw [← add_assoc]
    exact even_hammingDist_add_hammingDist_add_hammingDist x y c
  obtain ⟨k₁, hk₁⟩ := h1
  obtain ⟨k₂, hk₂⟩ := h2
  refine ⟨k₂ - k₁, ?_⟩
  omega

/-- In an even binary linear code $C$, if $U = \mathrm{d}(\bm{y}, \bm{x})$ and $U + t$ is odd for
$\bm{x} \in C$, then every codeword $\bm{c} \in C$ with $\mathrm{d}(\bm{y}, \bm{c}) \le t$ actually
satisfies $\mathrm{d}(\bm{y}, \bm{c}) \le t - 1$. -/
theorem hammingDist_le_sub_one_of_isEven_of_odd_add {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsEven C) {x c y : ι → ZMod 2} {t : ℕ}
    (hx : x ∈ C) (hc : c ∈ C) (hodd : Odd (hammingDist y x + t))
    (hle : hammingDist y c ≤ t) :
    hammingDist y c ≤ t - 1 := by
  have heven := even_hammingDist_add_hammingDist_of_isEven hC hx hc y
  have hne : hammingDist y c ≠ t := by
    intro heq
    rw [heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  omega

/-- **Forney's one-step algebraic Error-and-Erasure decoder**: returns `some c` if there exists a
codeword $\bm{c} \in \mathcal{C}$ satisfying
$\mathrm{E}(\bm{y}) + 2\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c}) < d_{\mathrm{min}}$, and
`none` otherwise. -/
noncomputable def forneyEaED (C : Set (ι → ZMod 2)) (dmin : ℕ)
    (y : ι → Option (ZMod 2)) : Option (ι → ZMod 2) := by
  classical
  exact if h : ∃ c ∈ C, erasureCount y + 2 * nonErasedDist y c < dmin then
    some h.choose
  else
    none

/-- Defining equation for `forneyEaED`. -/
theorem forneyEaED_def (C : Set (ι → ZMod 2)) (dmin : ℕ) (y : ι → Option (ZMod 2)) :
    forneyEaED C dmin y = by
      classical
      exact if h : ∃ c ∈ C, erasureCount y + 2 * nonErasedDist y c < dmin then
        some h.choose
      else
        none := rfl

/-- When $d_{\mathrm{min}} \le C.\mathrm{hammingMinDist}$, at most one codeword
$\bm{c} \in \mathcal{C}$ can satisfy Forney's decoding condition
$\mathrm{E}(\bm{y}) + 2\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c}) < d_{\mathrm{min}}$. -/
theorem eq_of_erasureCount_add_two_mul_nonErasedDist_lt {C : Set (ι → ZMod 2)} {dmin : ℕ}
    (hd : dmin ≤ C.hammingMinDist) {y : ι → Option (ZMod 2)} {c₁ c₂ : ι → ZMod 2}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : erasureCount y + 2 * nonErasedDist y c₁ < dmin)
    (h₂ : erasureCount y + 2 * nonErasedDist y c₂ < dmin) :
    c₁ = c₂ := by
  by_contra hne
  have hmin : dmin ≤ hammingDist c₁ c₂ := hd.trans (Set.hammingMinDist_le hc₁ hc₂ hne)
  have htri := hammingDist_le_erasureCount_add_nonErasedDist_add_nonErasedDist y c₁ c₂
  omega

/-- When $d_{\mathrm{min}} \le C.\mathrm{hammingMinDist}$ and $\bm{c} \in \mathcal{C}$ satisfies
$\mathrm{E}(\bm{y}) + 2\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c}) < d_{\mathrm{min}}$,
`forneyEaED C dmin y` uniquely outputs `some c`. -/
theorem forneyEaED_eq_some_of_lt {C : Set (ι → ZMod 2)} {dmin : ℕ}
    (hd : dmin ≤ C.hammingMinDist) {y : ι → Option (ZMod 2)} {c : ι → ZMod 2}
    (hc : c ∈ C) (hlt : erasureCount y + 2 * nonErasedDist y c < dmin) :
    forneyEaED C dmin y = some c := by
  classical
  have hex : ∃ c' ∈ C, erasureCount y + 2 * nonErasedDist y c' < dmin := ⟨c, hc, hlt⟩
  rw [forneyEaED_def]
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  exact eq_of_erasureCount_add_two_mul_nonErasedDist_lt hd hex.choose_spec.1 hc
    hex.choose_spec.2 hlt

/-- **Pure-erasure recovery for Forney algebraic decoding**: if $\bm{y}$ has no non-erased errors
relative to a codeword $\bm{c} \in \mathcal{C}$
($\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c}) = 0$) and fewer than $d_{\mathrm{min}}$
erasures ($\mathrm{E}(\bm{y}) < d_{\mathrm{min}}$), then `forneyEaED C dmin y = some c`. -/
theorem forneyEaED_eq_some_of_nonErasedDist_eq_zero {C : Set (ι → ZMod 2)} {dmin : ℕ}
    (hd : dmin ≤ C.hammingMinDist) {y : ι → Option (ZMod 2)} {c : ι → ZMod 2}
    (hc : c ∈ C) (hU : nonErasedDist y c = 0) (hE : erasureCount y < dmin) :
    forneyEaED C dmin y = some c :=
  forneyEaED_eq_some_of_lt hd hc (by omega)

/-- If no codeword in $\mathcal{C}$ satisfies Forney's radius bound, `forneyEaED` returns
`none`. -/
theorem forneyEaED_eq_none_of_forall_ge {C : Set (ι → ZMod 2)} {dmin : ℕ}
    {y : ι → Option (ZMod 2)}
    (h : ∀ c ∈ C, dmin ≤ erasureCount y + 2 * nonErasedDist y c) :
    forneyEaED C dmin y = none := by
  classical
  have hnot : ¬ ∃ c ∈ C, erasureCount y + 2 * nonErasedDist y c < dmin := by
    rintro ⟨c, hc, hlt⟩
    exact hlt.not_ge (h c hc)
  rw [forneyEaED_def]
  simp [hnot]

/-- Ternary-word output form of Forney's algebraic EaE decoder: outputs `fun i ↦ some (c i)` when
`forneyEaED C dmin y = some c`, and retains the input word `y` unchanged when
`forneyEaED C dmin y = none`. -/
noncomputable def forneyWord (C : Set (ι → ZMod 2)) (dmin : ℕ)
    (y : ι → Option (ZMod 2)) : ι → Option (ZMod 2) :=
  match forneyEaED C dmin y with
  | some c => fun i ↦ some (c i)
  | none => y

/-- Defining equation for `forneyWord`. -/
theorem forneyWord_def (C : Set (ι → ZMod 2)) (dmin : ℕ) (y : ι → Option (ZMod 2)) :
    forneyWord C dmin y =
      match forneyEaED C dmin y with
      | some c => fun i ↦ some (c i)
      | none => y := rfl

/-- When $d_{\mathrm{min}} \le C.\mathrm{hammingMinDist}$ and $\bm{c} \in \mathcal{C}$ satisfies
$\mathrm{E}(\bm{y}) + 2\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c}) < d_{\mathrm{min}}$,
`forneyWord C dmin y` outputs the erasure-free word `fun i ↦ some (c i)`. -/
theorem forneyWord_eq_some_of_lt {C : Set (ι → ZMod 2)} {dmin : ℕ}
    (hd : dmin ≤ C.hammingMinDist) {y : ι → Option (ZMod 2)} {c : ι → ZMod 2}
    (hc : c ∈ C) (hlt : erasureCount y + 2 * nonErasedDist y c < dmin) :
    forneyWord C dmin y = fun i ↦ some (c i) := by
  rw [forneyWord_def, forneyEaED_eq_some_of_lt hd hc hlt]

/-- When $d_{\mathrm{min}} \le C.\mathrm{hammingMinDist}$, $\bm{c} \in \mathcal{C}$,
$\mathrm{d}_{\sim\mathrm{E}(\bm{y})}(\bm{y}, \bm{c}) = 0$, and
$\mathrm{E}(\bm{y}) < d_{\mathrm{min}}$, `forneyWord C dmin y` recovers `fun i ↦ some (c i)`. -/
theorem forneyWord_eq_some_of_nonErasedDist_eq_zero {C : Set (ι → ZMod 2)} {dmin : ℕ}
    (hd : dmin ≤ C.hammingMinDist) {y : ι → Option (ZMod 2)} {c : ι → ZMod 2}
    (hc : c ∈ C) (hU : nonErasedDist y c = 0) (hE : erasureCount y < dmin) :
    forneyWord C dmin y = fun i ↦ some (c i) := by
  rw [forneyWord_def, forneyEaED_eq_some_of_nonErasedDist_eq_zero hd hc hU hE]

/-- When no codeword satisfies Forney's radius bound, `forneyWord C dmin y` returns `y`
unchanged. -/
theorem forneyWord_eq_self_of_forall_ge {C : Set (ι → ZMod 2)} {dmin : ℕ}
    {y : ι → Option (ZMod 2)}
    (h : ∀ c ∈ C, dmin ≤ erasureCount y + 2 * nonErasedDist y c) :
    forneyWord C dmin y = y := by
  rw [forneyWord_def, forneyEaED_eq_none_of_forall_ge h]

end EaED

section IdealAndMiscorrectionApprox

variable {ι : Type*}

/-- **Genie-aided ideal EaED**: given a candidate decoder output `w : Option (ι → ZMod 2)` and the
transmitted component codeword `x : ι → ZMod 2`, keeps `some x` if `w = some x` and outputs `none`
($\mathsf{fail}$) otherwise. -/
noncomputable def idealEaED (x : ι → ZMod 2) (w : Option (ι → ZMod 2)) : Option (ι → ZMod 2) :=
  @ite _ (w = some x) (Classical.dec _) (some x) none

/-- Defining equation for `idealEaED`. -/
theorem idealEaED_def (x : ι → ZMod 2) (w : Option (ι → ZMod 2)) :
    idealEaED x w = @ite _ (w = some x) (Classical.dec _) (some x) none := rfl

/-- `idealEaED` is miscorrection-free: whenever it outputs `some c`, `c = x`. -/
@[simp, grind =]
theorem idealEaED_eq_some_iff {x c : ι → ZMod 2} {w : Option (ι → ZMod 2)} :
    idealEaED x w = some c ↔ w = some x ∧ c = x := by
  rw [idealEaED_def]
  by_cases h : w = some x <;> simp [h, eq_comm]

/-- Asymptotic BDD miscorrection probability approximation $\frac{1}{t!}$ for $U > t$ in primitive
BCH codes (and for $U > t$ with $U + t$ even in eBCH codes). -/
noncomputable def bddMiscorrectionApprox (t : ℕ) : ℝ :=
  1 / (t.factorial : ℝ)

/-- Defining equation for `bddMiscorrectionApprox`. -/
theorem bddMiscorrectionApprox_def (t : ℕ) :
    bddMiscorrectionApprox t = 1 / (t.factorial : ℝ) := rfl

/-- Asymptotic EaED ($\mathcal{J} = 1$) miscorrection probability approximation
$1 - \bigl(1 - \frac{1}{t!}\bigr)^2$ when $2U + E \gg d_{\mathrm{min}}$. -/
noncomputable def eaedMiscorrectionApprox (t : ℕ) : ℝ :=
  1 - (1 - 1 / (t.factorial : ℝ)) ^ 2

/-- Defining equation for `eaedMiscorrectionApprox`. -/
theorem eaedMiscorrectionApprox_def (t : ℕ) :
    eaedMiscorrectionApprox t = 1 - (1 - 1 / (t.factorial : ℝ)) ^ 2 := rfl

/-- The asymptotic EaED miscorrection probability with two complementary test patterns is at least
as large as the single-pattern BDD miscorrection probability $\frac{1}{t!}$. -/
theorem bddMiscorrectionApprox_le_eaedMiscorrectionApprox (t : ℕ) :
    bddMiscorrectionApprox t ≤ eaedMiscorrectionApprox t := by
  rw [bddMiscorrectionApprox_def, eaedMiscorrectionApprox_def]
  have hpos : (1 : ℝ) ≤ (t.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos t
  have h0 : 0 ≤ (1 : ℝ) / (t.factorial : ℝ) := by positivity
  have h1 : (1 : ℝ) / (t.factorial : ℝ) ≤ 1 := div_le_one_of_le₀ hpos (by positivity)
  nlinarith

/-- Concrete evaluation at $t = 2$: $\frac{1}{2!} = \frac{1}{2}$ and
$1 - (1 - \frac{1}{2})^2 = \frac{3}{4}$. -/
theorem miscorrectionApprox_t_eq_two :
    bddMiscorrectionApprox 2 = 1 / 2 ∧ eaedMiscorrectionApprox 2 = 3 / 4 := by
  norm_num [bddMiscorrectionApprox_def, eaedMiscorrectionApprox_def, Nat.factorial]

end IdealAndMiscorrectionApprox

section ProductCodeForneySweeps

variable {n : ℕ}

/-- One row-decoding half-iteration of Forney algebraic EaE decoding on an $n \times n$ ternary
Product Code array: applies `forneyWord C dmin` independently to each row. -/
noncomputable def forneyRowSweep (C : Set (Fin n → ZMod 2)) (dmin : ℕ)
    (y : Fin n × Fin n → Option (ZMod 2)) : Fin n × Fin n → Option (ZMod 2) :=
  fun p ↦ forneyWord C dmin (fun j ↦ y (p.1, j)) p.2

/-- Defining equation for `forneyRowSweep`. -/
theorem forneyRowSweep_def (C : Set (Fin n → ZMod 2)) (dmin : ℕ)
    (y : Fin n × Fin n → Option (ZMod 2)) :
    forneyRowSweep C dmin y = fun p ↦ forneyWord C dmin (fun j ↦ y (p.1, j)) p.2 := rfl

@[simp, grind =]
theorem forneyRowSweep_apply (C : Set (Fin n → ZMod 2)) (dmin : ℕ)
    (y : Fin n × Fin n → Option (ZMod 2)) (p : Fin n × Fin n) :
    forneyRowSweep C dmin y p = forneyWord C dmin (fun j ↦ y (p.1, j)) p.2 := rfl

/-- One column-decoding half-iteration of Forney algebraic EaE decoding on an $n \times n$ ternary
Product Code array: applies `forneyWord C dmin` independently to each column. -/
noncomputable def forneyColSweep (C : Set (Fin n → ZMod 2)) (dmin : ℕ)
    (y : Fin n × Fin n → Option (ZMod 2)) : Fin n × Fin n → Option (ZMod 2) :=
  fun p ↦ forneyWord C dmin (fun i ↦ y (i, p.2)) p.1

/-- Defining equation for `forneyColSweep`. -/
theorem forneyColSweep_def (C : Set (Fin n → ZMod 2)) (dmin : ℕ)
    (y : Fin n × Fin n → Option (ZMod 2)) :
    forneyColSweep C dmin y = fun p ↦ forneyWord C dmin (fun i ↦ y (i, p.2)) p.1 := rfl

@[simp, grind =]
theorem forneyColSweep_apply (C : Set (Fin n → ZMod 2)) (dmin : ℕ)
    (y : Fin n × Fin n → Option (ZMod 2)) (p : Fin n × Fin n) :
    forneyColSweep C dmin y p = forneyWord C dmin (fun i ↦ y (i, p.2)) p.1 := rfl

/-- Row-wise pure-erasure recovery for a 2D Product Code: if $d_{\mathrm{min}} \le
C.\mathrm{hammingMinDist}$, $x \in \mathrm{productCode}(C)$, and every row of `y` has zero
non-erased errors relative to `x` and fewer than $d_{\mathrm{min}}$ erasures, then `forneyRowSweep`
uniquely recovers `fun p ↦ some (x p)`. -/
theorem forneyRowSweep_eq_some_of_forall_rows {C : LinearCode (ZMod 2) (Fin n)} {dmin : ℕ}
    (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    {y : Fin n × Fin n → Option (ZMod 2)}
    (hU : ∀ i : Fin n, nonErasedDist (fun j ↦ y (i, j)) (fun j ↦ x (i, j)) = 0)
    (hE : ∀ i : Fin n, erasureCount (fun j ↦ y (i, j)) < dmin) :
    forneyRowSweep (C : Set (Fin n → ZMod 2)) dmin y = fun p ↦ some (x p) := by
  ext ⟨i, j⟩
  rw [forneyRowSweep_apply,
    forneyWord_eq_some_of_nonErasedDist_eq_zero hd ((mem_productCode_iff.mp hx).1 i) (hU i) (hE i)]

/-- Column-wise pure-erasure recovery for a 2D Product Code: if $d_{\mathrm{min}} \le
C.\mathrm{hammingMinDist}$, $x \in \mathrm{productCode}(C)$, and every column of `y` has zero
non-erased errors relative to `x` and fewer than $d_{\mathrm{min}}$ erasures, then `forneyColSweep`
uniquely recovers `fun p ↦ some (x p)`. -/
theorem forneyColSweep_eq_some_of_forall_cols {C : LinearCode (ZMod 2) (Fin n)} {dmin : ℕ}
    (hd : dmin ≤ (C : Set (Fin n → ZMod 2)).hammingMinDist)
    {x : Fin n × Fin n → ZMod 2} (hx : x ∈ productCode C)
    {y : Fin n × Fin n → Option (ZMod 2)}
    (hU : ∀ j : Fin n, nonErasedDist (fun i ↦ y (i, j)) (fun i ↦ x (i, j)) = 0)
    (hE : ∀ j : Fin n, erasureCount (fun i ↦ y (i, j)) < dmin) :
    forneyColSweep (C : Set (Fin n → ZMod 2)) dmin y = fun p ↦ some (x p) := by
  ext ⟨i, j⟩
  rw [forneyColSweep_apply,
    forneyWord_eq_some_of_nonErasedDist_eq_zero hd ((mem_productCode_iff.mp hx).2 j) (hU j) (hE j)]

end ProductCodeForneySweeps

end Papers.arxiv_2607_13719
