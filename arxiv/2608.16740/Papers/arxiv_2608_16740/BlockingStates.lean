module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunqiu Fang, Rongxing Xu, "Codegree
   Thresholds for $\lambda$-Choosability of Graphs", arXiv:2608.16740 (v1),
   https://arxiv.org/abs/2608.16740. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16740.ArrayInequalities
public import Papers.arxiv_2608_16740.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Layer Parameters, Blocking Events, and Surrounded Vertices

This module formalizes under standard Lean axioms the disjoint color-pool setup, recursive layer
constants, recursive blocking-error functions, blocking states, blocking events, and surrounded
vertices for the deferred-exposure proof of finiteness of $f(\lambda)$:

- **Color pools, layer parameters, and recursive error bounds**: disjoint color pools $X_i$ of
  size $k_i^2$, half-sets (`HalfSet`), $k_i$-lists (`PoolList`), parameters $\alpha_i$
  (`alphaParam`) and $\rho_I$ (`rhoSetParam`), recursive layer constants $c_I$ (`layerConst`) and
  $\hat{c}_I$ (`layerUpperConst`), total layer weight $\widetilde{c}$ (`totalLayerConst`), and
  recursive blocking error functions $\varepsilon_I(d)$ (`blockingError`) tending to $0$ as
  $d \to \infty$ (`tendsto_blockingError_zero`).
- **Blocking states, blocking events, and surrounded vertices**: states $(S, I, \mathbf{P}_I)$
  (`BlockingState`), induced upper-layer domains (`upperLayer`, `layerSet`, `layerDom`), induced
  proper list colorings (`LayerColoring`), neighbor-used pool colors $\mathrm{Use}_j^\phi(u, S, I)$
  (`useColors`), pool-avoiding colorings (`AvoidsPools`), blocking events
  $\mathcal{E}(S, I, \mathbf{P}_I)$ (`BlockingEvent`) with terminal characterization at $I = [q]$
  (`blockingEvent_univ_iff`), surrounded vertices (`IsSurroundedAt`), and the recursive half-set
  hitting lemma (`useColors_meets_halfSet_of_isSurroundedAt`, `half_sq_add_one_le_card_useColors`).

## Main declarations

- `Papers.arxiv_2608_16740.PoolColor`, `Papers.arxiv_2608_16740.colorPool`,
  `Papers.arxiv_2608_16740.HalfSet`, `Papers.arxiv_2608_16740.PoolList`,
  `Papers.arxiv_2608_16740.alphaParam`, `Papers.arxiv_2608_16740.rhoSetParam`,
  `Papers.arxiv_2608_16740.layerConst`, `Papers.arxiv_2608_16740.layerUpperConst`,
  `Papers.arxiv_2608_16740.totalLayerConst`, `Papers.arxiv_2608_16740.blockingError`,
  `Papers.arxiv_2608_16740.tendsto_blockingError_zero`.
- `Papers.arxiv_2608_16740.BlockingState`, `Papers.arxiv_2608_16740.fullList`,
  `Papers.arxiv_2608_16740.upperLayer`, `Papers.arxiv_2608_16740.layerSet`,
  `Papers.arxiv_2608_16740.layerDom`, `Papers.arxiv_2608_16740.LayerColoring`,
  `Papers.arxiv_2608_16740.useColors`, `Papers.arxiv_2608_16740.AvoidsPools`,
  `Papers.arxiv_2608_16740.BlockingEvent`, `Papers.arxiv_2608_16740.blockingEvent_univ_iff`,
  `Papers.arxiv_2608_16740.IsSurroundedAt`,
  `Papers.arxiv_2608_16740.useColors_meets_halfSet_of_isSurroundedAt`,
  `Papers.arxiv_2608_16740.half_sq_add_one_le_card_useColors`.

## Source correspondence

- `20260818.tex`:
  - Section 3 (lines 426–473): `PoolColor`, `colorPool`, `alphaParam`, `rhoSetParam`, `layerConst`,
    `layerUpperConst`, `totalLayerConst`.
  - Section 3.1,
    `\label{lem:recursive-hit}` (lines 474–606): `BlockingState`, `useColors`, `AvoidsPools`,
    `BlockingEvent`, `blockingEvent_univ_iff`, `IsSurroundedAt`,
    `useColors_meets_halfSet_of_isSurroundedAt`, `half_sq_add_one_le_card_useColors`.
  - Section 3.2 (lines 614–631): `blockingError`, `tendsto_blockingError_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_16740

open Finset Filter Real
open scoped Topology

universe u

/-! ### Color pools, recursive layer constants, and blocking error functions -/

section Parameters

/-- Disjoint color pools $X_i$ of size $k_i^2$ indexed by $i \in \mathrm{Fin}\,q$. -/
abbrev PoolColor {q : ℕ} (k : Fin q → ℕ) : Type := Σ i : Fin q, Fin (k i ^ 2)

/-- Ambient color pool $X_i \subseteq \mathrm{PoolColor}\,k$ of size $k_i^2$. -/
def colorPool {q : ℕ} (k : Fin q → ℕ) (i : Fin q) : Finset (PoolColor k) :=
  Finset.univ.map ⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩

theorem colorPool_def {q : ℕ} (k : Fin q → ℕ) (i : Fin q) :
    colorPool k i =
      Finset.univ.map ⟨Sigma.mk i, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩ := by
  unfold colorPool; rfl

@[simp, grind =]
theorem card_colorPool {q : ℕ} (k : Fin q → ℕ) (i : Fin q) :
    (colorPool k i).card = k i ^ 2 := by
  simp [colorPool_def]

@[simp, grind =]
theorem mem_colorPool {q : ℕ} {k : Fin q → ℕ} {i : Fin q} {c : PoolColor k} :
    c ∈ colorPool k i ↔ c.1 = i := by
  rcases c with ⟨j, x⟩
  simp only [colorPool_def, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy⟩
    exact (Sigma.mk.injEq _ _ _ _ |>.mp hy).1.symm
  · rintro rfl
    exact ⟨x, rfl⟩

theorem pairwise_disjoint_colorPool {q : ℕ} (k : Fin q → ℕ) :
    Pairwise (fun i j ↦ Disjoint (colorPool k i) (colorPool k j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro c hci hcj
  rw [mem_colorPool] at hci hcj
  exact hij (hci.symm.trans hcj)

/-- Half-set of a pool $X_i$: a subset of $X_i$ of cardinality $\lceil k_i^2 / 2 \rceil =
(k_i^2 + 1) / 2$. -/
abbrev HalfSet {q : ℕ} (k : Fin q → ℕ) (i : Fin q) : Type :=
  {P : Finset (PoolColor k) // P ⊆ colorPool k i ∧ P.card = (k i ^ 2 + 1) / 2}

/-- Type of $k_i$-element subsets of the pool $X_i$. -/
abbrev PoolList {q : ℕ} (k : Fin q → ℕ) (i : Fin q) : Type :=
  {A : Finset (PoolColor k) // A ⊆ colorPool k i ∧ A.card = k i}

@[simp]
theorem card_halfSet {q : ℕ} (k : Fin q → ℕ) (i : Fin q) :
    Fintype.card (HalfSet k i) = Nat.choose (k i ^ 2) ((k i ^ 2 + 1) / 2) := by
  let e : HalfSet k i ≃ {P : Finset (colorPool k i) // P.card = (k i ^ 2 + 1) / 2} :=
    { toFun := fun ⟨P, hPsub, hPcard⟩ ↦
        ⟨P.subtype (· ∈ colorPool k i), by
          rwa [Finset.card_subtype, Finset.filter_mem_eq_inter,
            Finset.inter_eq_left.mpr hPsub]⟩
      invFun := fun ⟨P, hPcard⟩ ↦
        ⟨P.map ⟨Subtype.val, Subtype.val_injective⟩,
          fun x hx ↦ by
            obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
            exact y.2,
          by simpa using hPcard⟩
      left_inv := fun ⟨P, hPsub, hPcard⟩ ↦ by
        ext x
        simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun hx ↦ ⟨hPsub hx, hx⟩⟩
      right_inv := fun ⟨P, hPcard⟩ ↦ by
        ext ⟨x, hx⟩
        simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coeFn_mk,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩ }
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_coe, card_colorPool]

/-- The ratio $\alpha_i = \binom{\lfloor k_i^2 / 2 \rfloor + 1}{k_i} / \binom{k_i^2}{k_i}$. -/
noncomputable def alphaParam {q : ℕ} (k : Fin q → ℕ) (i : Fin q) : ℝ :=
  (Nat.choose (k i ^ 2 / 2 + 1) (k i) : ℝ) / (Nat.choose (k i ^ 2) (k i) : ℝ)

theorem alphaParam_def {q : ℕ} (k : Fin q → ℕ) (i : Fin q) :
    alphaParam k i =
      (Nat.choose (k i ^ 2 / 2 + 1) (k i) : ℝ) / (Nat.choose (k i ^ 2) (k i) : ℝ) := by
  unfold alphaParam; rfl

theorem alphaParam_pos {q : ℕ} {k : Fin q → ℕ} (_hk : ∀ i, 1 ≤ k i) (i : Fin q) :
    0 < alphaParam k i := by
  have hsq : 2 * k i ≤ k i ^ 2 + 2 := by nlinarith [_hk i]
  have h1 : k i ≤ k i ^ 2 / 2 + 1 := by omega
  have h2 : k i ≤ k i ^ 2 := by nlinarith [_hk i]
  have hn : 0 < Nat.choose (k i ^ 2 / 2 + 1) (k i) := Nat.choose_pos h1
  have hd : 0 < Nat.choose (k i ^ 2) (k i) := Nat.choose_pos h2
  rw [alphaParam_def]
  positivity

theorem alphaParam_le_one {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i) (i : Fin q) :
    alphaParam k i ≤ 1 := by
  have h1 : k i ^ 2 / 2 + 1 ≤ k i ^ 2 := by
    have hki := hk i
    rcases eq_or_lt_of_le hki with h1 | h2
    · rw [← h1]; norm_num
    · have : 2 ≤ k i ^ 2 := by nlinarith
      omega
  have hd : 0 < (Nat.choose (k i ^ 2) (k i) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith [hk i]))
  rw [alphaParam_def, div_le_one hd]
  exact_mod_cast Nat.choose_le_choose (k i) h1

/-- The ratio
$\rho_I = \prod_{i \in I} \binom{\lceil k_i^2 / 2 \rceil}{k_i} / \binom{k_i^2}{k_i}$. -/
noncomputable def rhoSetParam {q : ℕ} (k : Fin q → ℕ) (I : Finset (Fin q)) : ℝ :=
  ∏ i ∈ I, (Nat.choose ((k i ^ 2 + 1) / 2) (k i) : ℝ) / (Nat.choose (k i ^ 2) (k i) : ℝ)

theorem rhoSetParam_def {q : ℕ} (k : Fin q → ℕ) (I : Finset (Fin q)) :
    rhoSetParam k I =
      ∏ i ∈ I, (Nat.choose ((k i ^ 2 + 1) / 2) (k i) : ℝ) / (Nat.choose (k i ^ 2) (k i) : ℝ) := by
  unfold rhoSetParam; rfl

theorem rhoSetParam_pos {q : ℕ} {k : Fin q → ℕ} (_hk : ∀ i, 1 ≤ k i) (I : Finset (Fin q)) :
    0 < rhoSetParam k I := by
  rw [rhoSetParam_def]
  refine Finset.prod_pos fun i _ ↦ ?_
  have hsq : 2 * k i ≤ k i ^ 2 + 1 := by nlinarith [_hk i]
  have h1 : k i ≤ (k i ^ 2 + 1) / 2 := by omega
  have h2 : k i ≤ k i ^ 2 := by nlinarith [_hk i]
  have hn : 0 < Nat.choose ((k i ^ 2 + 1) / 2) (k i) := Nat.choose_pos h1
  have hd : 0 < Nat.choose (k i ^ 2) (k i) := Nat.choose_pos h2
  positivity

theorem rhoSetParam_le_one {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i) (I : Finset (Fin q)) :
    rhoSetParam k I ≤ 1 := by
  rw [rhoSetParam_def]
  refine Finset.prod_le_one₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_
  have hsq : 1 ≤ k i ^ 2 := by nlinarith [hk i]
  have h1 : (k i ^ 2 + 1) / 2 ≤ k i ^ 2 := by omega
  have hd : 0 < (Nat.choose (k i ^ 2) (k i) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by nlinarith [hk i]))
  rw [div_le_one hd]
  exact_mod_cast Nat.choose_le_choose (k i) h1

/-- Recursive layer constant $c_I$ for $I \subseteq \mathrm{Fin}\,q$, with $c_{[q]} = 1$,
$c_\varnothing = 0$, and
$c_I = \frac{12 \hat{c}_I \ln |\lambda|}{\rho_I \prod_{j \notin I} \alpha_j}$
for $\varnothing \subsetneq I \subsetneq [q]$. -/
noncomputable def layerConst {q : ℕ} (k : Fin q → ℕ) (I : Finset (Fin q)) : ℝ :=
  if hI : I.Nonempty then
    if htop : I = Finset.univ then 1
    else
      let cHat : ℝ :=
        ∑ J ∈ ((Finset.univ : Finset (Finset (Fin q))).filter (fun J ↦ I ⊂ J)).attach,
          layerConst k J.1
      (12 * cHat * Real.log (∑ i, k i : ℝ)) /
        (rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j)
  else 0
termination_by q - I.card
decreasing_by
  have hlt : I.card < J.1.card := Finset.card_lt_card (Finset.mem_filter.mp J.2).2
  have hJle : J.1.card ≤ q := by simpa [Fintype.card_fin] using Finset.card_le_univ J.1
  omega

/-- Upper cumulative layer constant $\hat{c}_I = \sum_{J \supsetneq I} c_J$. -/
noncomputable def layerUpperConst {q : ℕ} (k : Fin q → ℕ) (I : Finset (Fin q)) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun J ↦ I ⊂ J), layerConst k J

theorem layerUpperConst_def {q : ℕ} (k : Fin q → ℕ) (I : Finset (Fin q)) :
    layerUpperConst k I =
      ∑ J ∈ (Finset.univ : Finset (Finset (Fin q))).filter (fun J ↦ I ⊂ J),
        layerConst k J := by
  unfold layerUpperConst; rfl

@[simp, grind =]
theorem layerConst_empty {q : ℕ} (k : Fin q → ℕ) : layerConst k ∅ = 0 := by
  rw [layerConst]
  simp

@[simp, grind =]
theorem layerConst_univ {q : ℕ} (hq : 1 ≤ q) (k : Fin q → ℕ) :
    layerConst k Finset.univ = 1 := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [layerConst]
  simp

theorem layerConst_of_ssubset {q : ℕ} {k : Fin q → ℕ} {I : Finset (Fin q)}
    (hI : I.Nonempty) (hsub : I ⊂ Finset.univ) :
    layerConst k I =
      (12 * layerUpperConst k I * Real.log (∑ i, k i : ℝ)) /
        (rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j) := by
  have hne : I ≠ Finset.univ := hsub.ne
  conv_lhs => rw [layerConst]
  rw [dite_eq_left hI, dite_eq_right hne]
  simp only [Finset.sum_attach]
  rfl

theorem layerConst_pos {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i) :
    ∀ {I : Finset (Fin q)}, I.Nonempty → 0 < layerConst k I := by
  intro I
  induction hcard : q - I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    intro hI
    by_cases htop : I = Finset.univ
    · subst htop
      have hq : 1 ≤ q := by
        obtain ⟨i, _⟩ := hI
        exact Nat.succ_le_of_lt i.pos
      rw [layerConst_univ hq]
      norm_num
    · have hsub : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr htop
      rw [layerConst_of_ssubset hI hsub]
      have hq2 : 2 ≤ q := by
        obtain ⟨i, hi⟩ := hI
        obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hsub
        have hlt : ({i, j} : Finset (Fin q)).card ≤ q := by
          simpa using Finset.card_le_univ ({i, j} : Finset (Fin q))
        have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
        rwa [Finset.card_pair hij] at hlt
      have hsum2 : 2 ≤ ∑ i, k i := by
        calc
          2 ≤ q := hq2
          _ = ∑ _i : Fin q, 1 := by simp
          _ ≤ ∑ i, k i := Finset.sum_le_sum fun i _ ↦ hk i
      have hlog_pos : 0 < Real.log (∑ i, k i : ℝ) := by
        apply Real.log_pos
        exact_mod_cast (by omega : 1 < ∑ i, k i)
      have hhat_pos : 0 < layerUpperConst k I := by
        rw [layerUpperConst_def]
        refine Finset.sum_pos' (fun J hJ ↦ ?_) ⟨Finset.univ, ?_, ?_⟩
        · have hJss : I ⊂ J := (Finset.mem_filter.mp hJ).2
          have hJ_ne : J.Nonempty := hI.mono hJss.subset
          have hJcard : I.card < J.card := Finset.card_lt_card hJss
          have hJle : J.card ≤ q := by simpa using Finset.card_le_univ J
          have hIlt : I.card < q := by simpa using Finset.card_lt_card hsub
          exact (ih (q - J.card) (by omega) rfl hJ_ne).le
        · simp [hsub]
        · have hq1 : 1 ≤ q := by omega
          rw [layerConst_univ hq1]
          norm_num
      have hden_pos : 0 < rhoSetParam k I * ∏ j ∈ Finset.univ \ I, alphaParam k j :=
        mul_pos (rhoSetParam_pos hk I)
          (Finset.prod_pos fun j _ ↦ alphaParam_pos hk j)
      positivity

theorem layerConst_nonneg {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (I : Finset (Fin q)) : 0 ≤ layerConst k I := by
  by_cases hI : I.Nonempty
  · exact (layerConst_pos hk hI).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI, layerConst_empty]

theorem one_le_layerUpperConst {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    {I : Finset (Fin q)} (hsub : I ⊂ Finset.univ) : 1 ≤ layerUpperConst k I := by
  have hq : 1 ≤ q := by
    obtain ⟨j, _, _⟩ := Finset.exists_of_ssubset hsub
    exact Nat.succ_le_of_lt j.pos
  rw [layerUpperConst_def]
  calc
    (1 : ℝ) = layerConst k Finset.univ := (layerConst_univ hq k).symm
    _ ≤ ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin q) ↦ I ⊂ J), layerConst k J :=
        Finset.single_le_sum (fun J _ ↦ layerConst_nonneg hk J)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)

/-- Total layer weight $\widetilde{c} = \sum_{\varnothing \ne J \subseteq [q]} c_J$. -/
noncomputable def totalLayerConst {q : ℕ} (k : Fin q → ℕ) : ℝ :=
  ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin q) ↦ J.Nonempty), layerConst k J

theorem totalLayerConst_def {q : ℕ} (k : Fin q → ℕ) :
    totalLayerConst k =
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin q) ↦ J.Nonempty), layerConst k J := by
  unfold totalLayerConst; rfl

theorem totalLayerConst_eq_layerUpperConst_empty {q : ℕ} (k : Fin q → ℕ) :
    totalLayerConst k = layerUpperConst k ∅ := by
  rw [totalLayerConst_def, layerUpperConst_def]
  congr 1
  ext J
  simp [Finset.ssubset_iff_subset_ne, Finset.nonempty_iff_ne_empty, eq_comm]

theorem one_le_totalLayerConst {q : ℕ} (hq : 1 ≤ q) {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i) :
    1 ≤ totalLayerConst k := by
  rw [totalLayerConst_eq_layerUpperConst_empty]
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact one_le_layerUpperConst hk (Finset.empty_ssubset.mpr Finset.univ_nonempty)

theorem layerUpperConst_le_totalLayerConst {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    (I : Finset (Fin q)) : layerUpperConst k I ≤ totalLayerConst k := by
  rw [layerUpperConst_def, totalLayerConst_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun J hJ ↦ ?_) (fun J _ _ ↦ layerConst_nonneg hk J)
  have hJss : I ⊂ J := (Finset.mem_filter.mp hJ).2
  obtain ⟨x, hx, _⟩ := Finset.exists_of_ssubset hJss
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx⟩⟩

theorem layerConst_le_totalLayerConst {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i)
    {I : Finset (Fin q)} (hI : I.Nonempty) : layerConst k I ≤ totalLayerConst k :=
  Finset.single_le_sum (fun J _ ↦ layerConst_nonneg hk J)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)

/-- Recursive blocking error function $\varepsilon_I(d)$ for $I \subseteq \mathrm{Fin}\,q$ and
$d \in \mathbb{N}$. -/
noncomputable def blockingError {q : ℕ} (k : Fin q → ℕ) (I : Finset (Fin q)) (d : ℕ) : ℝ :=
  if hI : I.Nonempty then
    if htop : I = Finset.univ then Real.exp (-rhoSetParam k Finset.univ * Real.sqrt d)
    else
      Real.exp (-layerUpperConst k I * Real.sqrt d / 3) +
        4 * ∑ j ∈ ((Finset.univ : Finset (Fin q)) \ I).attach,
          (Nat.choose (k j.1 ^ 2) ((k j.1 ^ 2 + 1) / 2) : ℝ) *
            blockingError k (insert j.1 I) d +
        Real.exp (-layerConst k I * rhoSetParam k I * Real.sqrt d / 16) +
        Real.exp (-layerUpperConst k I * Real.sqrt d * Real.log (∑ i, k i : ℝ))
  else 1
termination_by q - I.card
decreasing_by
  have hj : j.1 ∉ I := (Finset.mem_sdiff.mp j.2).2
  have hlt : I.card < (insert j.1 I).card := by rw [Finset.card_insert_of_notMem hj]; omega
  have hle : (insert j.1 I).card ≤ q := by simpa using Finset.card_le_univ (insert j.1 I)
  omega

@[simp]
theorem blockingError_univ {q : ℕ} (hq : 1 ≤ q) (k : Fin q → ℕ) (d : ℕ) :
    blockingError k Finset.univ d = Real.exp (-rhoSetParam k Finset.univ * Real.sqrt d) := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [blockingError]
  simp

theorem blockingError_of_ssubset {q : ℕ} {k : Fin q → ℕ} {I : Finset (Fin q)}
    (hI : I.Nonempty) (hsub : I ⊂ Finset.univ) (d : ℕ) :
    blockingError k I d =
      Real.exp (-layerUpperConst k I * Real.sqrt d / 3) +
        4 * ∑ j ∈ Finset.univ \ I,
          (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) *
            blockingError k (insert j I) d +
        Real.exp (-layerConst k I * rhoSetParam k I * Real.sqrt d / 16) +
        Real.exp (-layerUpperConst k I * Real.sqrt d * Real.log (∑ i, k i : ℝ)) := by
  conv_lhs => rw [blockingError]
  rw [dite_eq_left hI, dite_eq_right hsub.ne]
  have hsum :
      (∑ j ∈ ((Finset.univ : Finset (Fin q)) \ I).attach,
        (Nat.choose (k j.1 ^ 2) ((k j.1 ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j.1 I) d) =
        ∑ j ∈ Finset.univ \ I,
          (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d :=
    Finset.sum_attach ((Finset.univ : Finset (Fin q)) \ I)
      (fun j ↦ (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d)
  rw [hsum]

theorem blockingError_nonneg {q : ℕ} (k : Fin q → ℕ) (I : Finset (Fin q)) (d : ℕ) :
    0 ≤ blockingError k I d := by
  induction hcard : q - I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hI : I.Nonempty
    · by_cases htop : I = Finset.univ
      · subst htop
        have hq : 1 ≤ q := by
          obtain ⟨i, _⟩ := hI
          exact Nat.succ_le_of_lt i.pos
        rw [blockingError_univ hq]
        positivity
      · have hsub : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr htop
        rw [blockingError_of_ssubset hI hsub]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ \ I,
            (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d := by
          refine Finset.sum_nonneg fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) ?_
          have hj_not : j ∉ I := (Finset.mem_sdiff.mp hj).2
          have hlt : I.card < (insert j I).card := by
            rw [Finset.card_insert_of_notMem hj_not]; omega
          have hle : (insert j I).card ≤ q := by simpa using Finset.card_le_univ (insert j I)
          exact ih (q - (insert j I).card) (by omega) (insert j I) rfl
        positivity
    · rw [blockingError, dite_eq_right hI]
      norm_num

private lemma tendsto_exp_neg_mul_sqrt_nat {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ ↦ Real.exp (-c * Real.sqrt d)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun d : ℕ ↦ Real.sqrt d) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun d : ℕ ↦ -c * Real.sqrt d) atTop atBot :=
    (Filter.tendsto_const_mul_atBot_iff_neg (f := fun d : ℕ ↦ Real.sqrt d) hsqrt).mpr
      (neg_lt_zero.mpr hc)
  exact Real.tendsto_exp_atBot.comp hmul

theorem tendsto_blockingError_zero {q : ℕ} {k : Fin q → ℕ} (hk : ∀ i, 1 ≤ k i) :
    ∀ {I : Finset (Fin q)}, I.Nonempty → Tendsto (blockingError k I) atTop (nhds 0) := by
  intro I
  induction hcard : q - I.card using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    intro hI
    by_cases htop : I = Finset.univ
    · subst htop
      have hq : 1 ≤ q := by
        obtain ⟨i, _⟩ := hI
        exact Nat.succ_le_of_lt i.pos
      have ht := tendsto_exp_neg_mul_sqrt_nat (rhoSetParam_pos hk Finset.univ)
      exact ht.congr (fun d ↦ (blockingError_univ hq k d).symm)
    · have hsub : I ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr htop
      have hq2 : 2 ≤ q := by
        obtain ⟨i, hi⟩ := hI
        obtain ⟨j, _, hj⟩ := Finset.exists_of_ssubset hsub
        have hlt : ({i, j} : Finset (Fin q)).card ≤ q := by
          simpa using Finset.card_le_univ ({i, j} : Finset (Fin q))
        have hij : i ≠ j := fun h ↦ by subst h; exact hj hi
        rwa [Finset.card_pair hij] at hlt
      have hlog_pos : 0 < Real.log (∑ i, k i : ℝ) := by
        apply Real.log_pos
        have : 2 ≤ ∑ i, k i :=
          calc
            2 ≤ q := hq2
            _ = ∑ _i : Fin q, 1 := by simp
            _ ≤ ∑ i, k i := Finset.sum_le_sum fun i _ ↦ hk i
        exact_mod_cast (by omega : 1 < ∑ i, k i)
      have hhat_pos : 0 < layerUpperConst k I :=
        lt_of_lt_of_le zero_lt_one (one_le_layerUpperConst hk hsub)
      have hcI_pos : 0 < layerConst k I := layerConst_pos hk hI
      have hrho_pos : 0 < rhoSetParam k I := rhoSetParam_pos hk I
      have ht1 : Tendsto (fun d : ℕ ↦ Real.exp (-layerUpperConst k I * Real.sqrt d / 3))
          atTop (nhds 0) := by
        have h := tendsto_exp_neg_mul_sqrt_nat (c := layerUpperConst k I / 3) (by positivity)
        exact h.congr fun d ↦ by ring_nf
      have ht2 : Tendsto
          (fun d : ℕ ↦ 4 * ∑ j ∈ Finset.univ \ I,
            (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d)
          atTop (nhds 0) := by
        have hterm : ∀ j ∈ Finset.univ \ I, Tendsto
            (fun d : ℕ ↦
              (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d)
            atTop (nhds 0) := by
          intro j hj
          have hj_not : j ∉ I := (Finset.mem_sdiff.mp hj).2
          have hlt : I.card < (insert j I).card := by
            rw [Finset.card_insert_of_notMem hj_not]; omega
          have hle : (insert j I).card ≤ q := by simpa using Finset.card_le_univ (insert j I)
          have h_ih := ih (q - (insert j I).card) (by omega) rfl (Finset.insert_nonempty j I)
          simpa using h_ih.const_mul (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ)
        have hsum_t : ∀ (S : Finset (Fin q)), S ⊆ Finset.univ \ I → Tendsto
            (fun d : ℕ ↦ ∑ j ∈ S,
              (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d)
            atTop (nhds 0) := by
          intro S
          refine Finset.cons_induction_on S (fun _ ↦ by simp) ?_
          intro a s ha ihs hsub
          have ha_mem : a ∈ Finset.univ \ I := hsub (Finset.mem_cons_self a s)
          have hs_sub : s ⊆ Finset.univ \ I :=
            fun x hx ↦ hsub (Finset.mem_cons.mpr (Or.inr hx))
          have hadd := (hterm a ha_mem).add (ihs hs_sub)
          simp only [add_zero] at hadd
          exact hadd.congr fun d ↦ (Finset.sum_cons ha).symm
        simpa using (hsum_t (Finset.univ \ I) Subset.rfl).const_mul (4 : ℝ)
      have ht3 : Tendsto
          (fun d : ℕ ↦ Real.exp (-layerConst k I * rhoSetParam k I * Real.sqrt d / 16))
          atTop (nhds 0) := by
        have h := tendsto_exp_neg_mul_sqrt_nat
          (c := layerConst k I * rhoSetParam k I / 16) (by positivity)
        exact h.congr fun d ↦ by ring_nf
      have ht4 : Tendsto
          (fun d : ℕ ↦ Real.exp (-layerUpperConst k I * Real.sqrt d * Real.log (∑ i, k i : ℝ)))
          atTop (nhds 0) := by
        have h := tendsto_exp_neg_mul_sqrt_nat
          (c := layerUpperConst k I * Real.log (∑ i, k i : ℝ)) (by positivity)
        exact h.congr fun d ↦ by ring_nf
      have hcomb : Tendsto (fun d : ℕ ↦
          Real.exp (-layerUpperConst k I * Real.sqrt d / 3) +
            4 * ∑ j ∈ Finset.univ \ I,
              (Nat.choose (k j ^ 2) ((k j ^ 2 + 1) / 2) : ℝ) * blockingError k (insert j I) d +
            Real.exp (-layerConst k I * rhoSetParam k I * Real.sqrt d / 16) +
            Real.exp (-layerUpperConst k I * Real.sqrt d * Real.log (∑ i, k i : ℝ)))
          atTop (nhds (0 + 0 + 0 + 0)) := ((ht1.add ht2).add ht3).add ht4
      rw [add_zero, add_zero, add_zero] at hcomb
      exact hcomb.congr (fun d ↦ (blockingError_of_ssubset hI hsub d).symm)

end Parameters

/-! ### Blocking states, events, surrounded vertices, and recursive hitting -/

section StatesAndEvents

/-- A blocking state $(S, I, \mathbf{P}_I)$ for a graph $G$ on `V` and parts `k : Fin q → ℕ`:
$S \subseteq V$, $I \subseteq \mathrm{Fin}\,q$, $|S| = |I|$, and a half-set $P_i$ of $X_i$ for
every $i \in I$. -/
structure BlockingState (V : Type*) {q : ℕ} (k : Fin q → ℕ) where
  /-- Vertex subset $S \subseteq V$. -/
  S : Finset V
  /-- Pool index subset $I \subseteq \mathrm{Fin}\,q$. -/
  I : Finset (Fin q)
  /-- Cardinality matching $|S| = |I|$. -/
  card_eq : S.card = I.card
  /-- Family of half-sets $P_i \subseteq X_i$ for $i \in I$. -/
  halfSets : (i : I) → HalfSet k i.1

/-- The list assignment `L v = ⋃ i, L_part v i` formed from per-pool components. -/
def fullList {V : Type*} {q : ℕ} {k : Fin q → ℕ}
    (L_part : V → (i : Fin q) → PoolList k i) (v : V) : Finset (PoolColor k) :=
  Finset.univ.biUnion (fun i ↦ (L_part v i).1)

theorem fullList_def {V : Type*} {q : ℕ} {k : Fin q → ℕ}
    (L_part : V → (i : Fin q) → PoolList k i) (v : V) :
    fullList L_part v = Finset.univ.biUnion (fun i ↦ (L_part v i).1) := by
  unfold fullList; rfl

theorem mem_fullList_iff {V : Type*} {q : ℕ} {k : Fin q → ℕ}
    {L_part : V → (i : Fin q) → PoolList k i} {v : V} {c : PoolColor k} :
    c ∈ fullList L_part v ↔ c ∈ (L_part v c.1).1 := by
  rw [fullList_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, -, hci⟩
    have hc := (L_part v i).2.1 hci
    rw [mem_colorPool] at hc
    subst hc
    exact hci
  · intro hc
    exact ⟨c.1, Finset.mem_univ _, hc⟩

/-- Upper layer union $\hat{B}_I = \{v \in V \mid I \subsetneq \text{label}(v)\}$. -/
noncomputable def upperLayer {V : Type*} [Fintype V] {q : ℕ}
    (label : V → Finset (Fin q)) (I : Finset (Fin q)) : Finset V :=
  by classical exact Finset.univ.filter (fun v ↦ I ⊂ label v)

@[simp, grind =]
theorem mem_upperLayer {V : Type*} [Fintype V] {q : ℕ}
    {label : V → Finset (Fin q)} {I : Finset (Fin q)} {v : V} :
    v ∈ upperLayer label I ↔ I ⊂ label v := by
  classical
  simp [upperLayer]

@[simp]
theorem upperLayer_univ {V : Type*} [Fintype V] {q : ℕ} (label : V → Finset (Fin q)) :
    upperLayer label Finset.univ = ∅ := by
  ext v
  simp only [mem_upperLayer, Finset.notMem_empty, iff_false]
  intro h
  exact h.not_ge (Finset.subset_univ _)

theorem upperLayer_antitone {V : Type*} [Fintype V] {q : ℕ} (label : V → Finset (Fin q)) :
    Antitone (upperLayer label) := by
  intro I J hIJ v hv
  rw [mem_upperLayer] at hv ⊢
  exact lt_of_le_of_lt hIJ hv

/-- Layer set $B_I = \{v \in V \mid \text{label}(v) = I\}$. -/
noncomputable def layerSet {V : Type*} [Fintype V] {q : ℕ} (label : V → Finset (Fin q))
    (I : Finset (Fin q)) : Finset V :=
  by classical exact Finset.univ.filter (fun v ↦ label v = I)

@[simp, grind =]
theorem mem_layerSet {V : Type*} [Fintype V] {q : ℕ}
    {label : V → Finset (Fin q)} {I : Finset (Fin q)} {v : V} :
    v ∈ layerSet label I ↔ label v = I := by
  classical
  simp [layerSet]

theorem layerSet_subset_upperLayer {V : Type*} [Fintype V] {q : ℕ}
    {label : V → Finset (Fin q)} {I J : Finset (Fin q)} (hIJ : I ⊂ J) :
    layerSet label J ⊆ upperLayer label I := by
  intro v hv
  rw [mem_layerSet] at hv
  rw [mem_upperLayer, hv]
  exact hIJ

theorem layerSet_disjoint_upperLayer {V : Type*} [Fintype V] {q : ℕ}
    (label : V → Finset (Fin q)) (I : Finset (Fin q)) :
    Disjoint (layerSet label I) (upperLayer label I) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_layerSet] at hv1
  rw [mem_upperLayer, hv1] at hv2
  exact hv2.ne rfl

/-- Induced domain `layerDom G label S I := upperLayer label I ∩ G.commonNeighborsFinset S`. -/
noncomputable def layerDom {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    (label : V → Finset (Fin q)) (S : Finset V) (I : Finset (Fin q)) : Finset V :=
  by classical exact upperLayer label I ∩ G.commonNeighborsFinset S

@[simp]
theorem mem_layerDom {V : Type*} [Fintype V] {q : ℕ} {G : SimpleGraph V}
    {label : V → Finset (Fin q)} {S : Finset V} {I : Finset (Fin q)} {v : V} :
    v ∈ layerDom G label S I ↔ I ⊂ label v ∧ v ∈ G.commonNeighborsOf (S : Set V) := by
  classical
  simp [layerDom, SimpleGraph.mem_commonNeighborsFinset, SimpleGraph.mem_commonNeighborsOf]

/-- Proper $L$-coloring of the induced subgraph $G[\hat{B}_I \cap N_G(S)]$. -/
abbrev LayerColoring {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (L_part : V → (i : Fin q) → PoolList k i)
    (label : V → Finset (Fin q)) (S : Finset V) (I : Finset (Fin q)) : Type _ :=
  {ϕ : G.induce (layerDom G label S I : Set V) |>.Coloring (PoolColor k) //
    ∀ v : layerDom G label S I, ϕ v ∈ fullList L_part v.1}

/-- Color set $\mathrm{Use}_j^\phi(u, S, I) = \phi(\hat{B}_I \cap N_G(S) \cap N_G(u)) \cap X_j$. -/
noncomputable def useColors {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {S : Finset V} {I : Finset (Fin q)}
    (ϕ : LayerColoring G L_part label S I) (u : V) (j : Fin q) : Finset (PoolColor k) :=
  by
    classical
    exact (Finset.univ.filter (fun v : layerDom G label S I ↦ G.Adj u v.1)).image ϕ.1 ∩
      colorPool k j

theorem useColors_def {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {S : Finset V} {I : Finset (Fin q)}
    (ϕ : LayerColoring G L_part label S I) (u : V) (j : Fin q) :
    useColors ϕ u j =
      @Finset.image (layerDom G label S I) (PoolColor k) _ ϕ.1
        (@Finset.filter (layerDom G label S I) (fun v ↦ G.Adj u v.1) (Classical.decPred _)
          Finset.univ) ∩ colorPool k j := by
  classical
  unfold useColors
  rfl

@[simp, grind =]
theorem mem_useColors {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {S : Finset V} {I : Finset (Fin q)}
    {ϕ : LayerColoring G L_part label S I} {u : V} {j : Fin q} {c : PoolColor k} :
    c ∈ useColors ϕ u j ↔
      c ∈ colorPool k j ∧ ∃ v : layerDom G label S I, G.Adj u v.1 ∧ ϕ.1 v = c := by
  classical
  rw [useColors_def, Finset.mem_inter, Finset.mem_image, and_comm]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem useColors_subset_colorPool {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {S : Finset V} {I : Finset (Fin q)}
    (ϕ : LayerColoring G L_part label S I) (u : V) (j : Fin q) :
    useColors ϕ u j ⊆ colorPool k j := by
  intro c hc
  exact (mem_useColors.mp hc).1

/-- A proper $L$-coloring $\phi$ of $G[\hat{B}_I \cap N_G(S)]$ avoids $\mathbf{P}_I$ if it uses
no color in $\bigcup_{i \in I} P_i$. -/
def AvoidsPools {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {S : Finset V} {I : Finset (Fin q)}
    (halfSets : (i : I) → HalfSet k i.1) (ϕ : LayerColoring G L_part label S I) : Prop :=
  ∀ (v : layerDom G label S I) (i : I), ϕ.1 v ∉ (halfSets i).1

theorem avoidsPools_def {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {S : Finset V} {I : Finset (Fin q)}
    (halfSets : (i : I) → HalfSet k i.1) (ϕ : LayerColoring G L_part label S I) :
    AvoidsPools halfSets ϕ = ∀ (v : layerDom G label S I) (i : I), ϕ.1 v ∉ (halfSets i).1 := by
  unfold AvoidsPools; rfl

/-- The blocking event $\mathcal{E}(S, I, \mathbf{P}_I)$ for a state `(S, I, P_I)`: every proper
$L$-coloring $\phi$ of $G[\hat{B}_I \cap N_G(S)]$ avoiding $\mathbf{P}_I$ is blocked by some
vertex $u \in B_I \cap N_G(S)$ with $L_i(u) \subseteq P_i$ ($i \in I$) and
$L_j(u) \subseteq \mathrm{Use}_j^\phi(u, S, I)$ ($j \notin I$). -/
def BlockingEvent {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (L_part : V → (i : Fin q) → PoolList k i)
    (label : V → Finset (Fin q)) (st : BlockingState V k) : Prop :=
  ∀ ϕ : LayerColoring G L_part label st.S st.I,
    AvoidsPools st.halfSets ϕ →
      ∃ u ∈ layerSet label st.I, u ∈ G.commonNeighborsOf (st.S : Set V) ∧
        (∀ i : st.I, (L_part u i.1).1 ⊆ (st.halfSets i).1) ∧
          (∀ j ∉ st.I, (L_part u j).1 ⊆ useColors ϕ u j)

theorem blockingEvent_def {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (L_part : V → (i : Fin q) → PoolList k i)
    (label : V → Finset (Fin q)) (st : BlockingState V k) :
    BlockingEvent G L_part label st =
      ∀ ϕ : LayerColoring G L_part label st.S st.I,
        AvoidsPools st.halfSets ϕ →
          ∃ u ∈ layerSet label st.I, u ∈ G.commonNeighborsOf (st.S : Set V) ∧
            (∀ i : st.I, (L_part u i.1).1 ⊆ (st.halfSets i).1) ∧
              (∀ j ∉ st.I, (L_part u j).1 ⊆ useColors ϕ u j) := by
  unfold BlockingEvent; rfl

/-- Terminal characterization of $\mathcal{E}(S, [q], \mathbf{P}_{[q]})$: it holds if and only if
there exists $w \in B_{[q]} \cap N_G(S)$ with $L_i(w) \subseteq P_i$ for all $i \in [q]$. -/
theorem blockingEvent_univ_iff {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {st : BlockingState V k} (hst : st.I = Finset.univ) :
    BlockingEvent G L_part label st ↔
      ∃ w ∈ layerSet label Finset.univ, w ∈ G.commonNeighborsOf (st.S : Set V) ∧
        ∀ i : st.I, (L_part w i.1).1 ⊆ (st.halfSets i).1 := by
  classical
  have hdom_empty : layerDom G label st.S st.I = ∅ := by
    rw [layerDom, hst, upperLayer_univ, Finset.empty_inter]
  have : IsEmpty (layerDom G label st.S st.I) :=
    ⟨fun ⟨v, hv⟩ ↦ by rw [hdom_empty] at hv; exact Finset.notMem_empty v hv⟩
  let ϕ₀ : LayerColoring G L_part label st.S st.I :=
    ⟨SimpleGraph.Coloring.ofIsEmpty, fun v ↦ isEmptyElim v⟩
  have hϕ₀ : AvoidsPools st.halfSets ϕ₀ := fun v ↦ isEmptyElim v
  constructor
  · intro hblk
    obtain ⟨w, hw_layer, hw_nbr, hsub, _⟩ := hblk ϕ₀ hϕ₀
    refine ⟨w, ?_, hw_nbr, hsub⟩
    simpa [hst] using hw_layer
  · rintro ⟨w, hw_layer, hw_nbr, hsub⟩ ϕ _
    refine ⟨w, ?_, hw_nbr, hsub, fun j hj ↦ False.elim (hj (hst ▸ Finset.mem_univ j))⟩
    simpa [hst] using hw_layer

/-- Extending a blocking state $(S, I, \mathbf{P}_I)$ by a vertex $u \in N_G(S)$, an index
$j \notin I$, and a half-set $P_j$ of $X_j$. -/
noncomputable def BlockingState.extend {V : Type*} {q : ℕ} {k : Fin q → ℕ}
    (st : BlockingState V k) {u : V} (hu : u ∈ st.S → False)
    {j : Fin q} (hj : j ∉ st.I) (Pj : HalfSet k j) : BlockingState V k where
  S := by classical exact insert u st.S
  I := by classical exact insert j st.I
  card_eq := by
    classical
    rw [Finset.card_insert_of_notMem hu, Finset.card_insert_of_notMem hj, st.card_eq]
  halfSets := fun i ↦ by
    classical
    exact if hiI : i.1 ∈ st.I then st.halfSets ⟨i.1, hiI⟩
    else
      have hij : i.1 = j := by
        have hm : i.1 ∈ insert j st.I := i.2
        exact (Finset.mem_insert.mp hm).resolve_right hiI
      ⟨Pj.1, hij.symm ▸ Pj.2.1, hij.symm ▸ Pj.2.2⟩

theorem extend_I_eq {V : Type*} {q : ℕ} {k : Fin q → ℕ}
    (st : BlockingState V k) {u : V} (huS : u ∉ st.S) {j : Fin q} (hj : j ∉ st.I)
    (Pj : HalfSet k j) : (st.extend huS hj Pj).I = insert j st.I := by
  unfold BlockingState.extend
  exact congr_arg (fun inst : DecidableEq (Fin q) ↦
    @Insert.insert (Fin q) (Finset (Fin q)) (@Finset.instInsert (Fin q) inst) j st.I)
    (Subsingleton.elim _ _)

@[simp]
theorem BlockingState.coe_extend_S {V : Type*} {q : ℕ} {k : Fin q → ℕ}
    (st : BlockingState V k) {u : V} (huS : u ∉ st.S) {j : Fin q} (hj : j ∉ st.I)
    (Pj : HalfSet k j) :
    ((st.extend huS hj Pj).S : Set V) = insert u (st.S : Set V) := by
  classical
  unfold BlockingState.extend
  simp

/-- A vertex $u \in N_G(S) \setminus \hat{B}_I$ is surrounded at $(S, I, \mathbf{P}_I)$ if for
every $j \notin I$ and every half-set $P_j$ of $X_j$, the extended state
$(S \cup \{u\}, I \cup \{j\}, \mathbf{P}_{I \cup \{j\}})$ is blocking. -/
def IsSurroundedAt {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (L_part : V → (i : Fin q) → PoolList k i)
    (label : V → Finset (Fin q)) (st : BlockingState V k) (u : V) : Prop :=
  u ∈ G.commonNeighborsOf (st.S : Set V) ∧ u ∉ upperLayer label st.I ∧
    ∀ (j : Fin q) (hj : j ∉ st.I) (Pj : HalfSet k j)
      (huS : u ∉ st.S),
      BlockingEvent G L_part label (st.extend huS hj Pj)

theorem isSurroundedAt_def {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    (G : SimpleGraph V) (L_part : V → (i : Fin q) → PoolList k i)
    (label : V → Finset (Fin q)) (st : BlockingState V k) (u : V) :
    IsSurroundedAt G L_part label st u =
      (u ∈ G.commonNeighborsOf (st.S : Set V) ∧ u ∉ upperLayer label st.I ∧
        ∀ (j : Fin q) (hj : j ∉ st.I) (Pj : HalfSet k j)
          (huS : u ∉ st.S),
          BlockingEvent G L_part label (st.extend huS hj Pj)) := by
  unfold IsSurroundedAt; rfl

/-- If $u$ is surrounded at $(S, I, \mathbf{P}_I)$ and $\phi$ is a proper $L$-coloring of
$G[\hat{B}_I \cap N_G(S)]$ avoiding $\mathbf{P}_I$, then $\mathrm{Use}_j^\phi(u, S, I)$
meets every half-set of $X_j$ for every $j \notin I$. -/
theorem useColors_meets_halfSet_of_isSurroundedAt {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {st : BlockingState V k} {u : V}
    (hsurr : IsSurroundedAt G L_part label st u)
    {ϕ : LayerColoring G L_part label st.S st.I}
    (havoid : AvoidsPools st.halfSets ϕ) {j : Fin q} (hj : j ∉ st.I) (Pj : HalfSet k j) :
    (useColors ϕ u j ∩ Pj.1).Nonempty := by
  classical
  by_contra hdisj
  rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hdisj
  have huS : u ∉ st.S := fun h ↦ notMem_commonNeighborsOf_of_mem h hsurr.1
  let st' := st.extend huS hj Pj
  have hblk : BlockingEvent G L_part label st' := hsurr.2.2 j hj Pj huS
  have hdom_sub : ∀ v : layerDom G label st'.S st'.I, v.1 ∈ layerDom G label st.S st.I := by
    intro ⟨v, hv⟩
    rw [mem_layerDom] at hv ⊢
    refine ⟨?_, ?_⟩
    · have hIJ : st.I ⊂ st'.I := (extend_I_eq st huS hj Pj) ▸ Finset.ssubset_insert hj
      exact lt_of_lt_of_le hIJ hv.1.le
    · rw [SimpleGraph.mem_commonNeighborsOf] at hv ⊢
      intro w hw
      exact hv.2 w (by rw [BlockingState.coe_extend_S]; exact Set.mem_insert_of_mem u hw)
  let emb : layerDom G label st'.S st'.I ↪ layerDom G label st.S st.I :=
    ⟨fun v ↦ ⟨v.1, hdom_sub v⟩, fun a b h ↦ by
      cases a; cases b; simp only [Subtype.mk.injEq] at h; subst h; rfl⟩
  let ϕ' : LayerColoring G L_part label st'.S st'.I :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ ϕ.1 (emb v))
      (fun {a b} hab heq ↦
        ϕ.1.valid (show (G.induce (layerDom G label st.S st.I : Set V)).Adj (emb a) (emb b)
          from hab) heq),
      fun v ↦ ϕ.2 (emb v)⟩
  have havoid' : AvoidsPools st'.halfSets ϕ' := by
    intro v i
    by_cases hiI : i.1 ∈ st.I
    · have hst'eq : (st'.halfSets i).1 = (st.halfSets ⟨i.1, hiI⟩).1 := by
        simp [st', BlockingState.extend, hiI]
      rw [hst'eq]
      exact havoid (emb v) ⟨i.1, hiI⟩
    · have hst'eq : (st'.halfSets i).1 = Pj.1 := by
        simp [st', BlockingState.extend, hiI]
      rw [hst'eq]
      intro hmem
      have huse : ϕ.1 (emb v) ∈ useColors ϕ u j := by
        rw [mem_useColors]
        refine ⟨Pj.2.1 hmem, emb v, ?_, rfl⟩
        have hvS' := (mem_layerDom.mp v.2).2
        exact SimpleGraph.mem_commonNeighborsOf.mp hvS' u
          (by rw [BlockingState.coe_extend_S]; exact Set.mem_insert u _)
      exact Finset.disjoint_left.mp hdisj huse hmem
  obtain ⟨z, hz_layer, hz_nbr, hz_pres, hz_blk⟩ := hblk ϕ' havoid'
  have hz_in_dom : z ∈ layerDom G label st.S st.I := by
    rw [mem_layerSet] at hz_layer
    rw [mem_layerDom]
    refine ⟨?_, ?_⟩
    · rw [hz_layer]
      exact (extend_I_eq st huS hj Pj) ▸ Finset.ssubset_insert hj
    · rw [SimpleGraph.mem_commonNeighborsOf] at hz_nbr ⊢
      intro w hw
      exact hz_nbr w (by rw [BlockingState.coe_extend_S]; exact Set.mem_insert_of_mem u hw)
  let zDom : layerDom G label st.S st.I := ⟨z, hz_in_dom⟩
  have hcz_mem : ϕ.1 zDom ∈ fullList L_part z := ϕ.2 zDom
  rw [mem_fullList_iff] at hcz_mem
  set r : Fin q := (ϕ.1 zDom).1
  by_cases hrI : r ∈ st.I
  · have hr' : r ∈ st'.I := by rw [extend_I_eq]; exact Finset.mem_insert_of_mem hrI
    have hsub := hz_pres ⟨r, hr'⟩
    have hst'eq : (st'.halfSets ⟨r, hr'⟩).1 = (st.halfSets ⟨r, hrI⟩).1 := by
      simp [st', BlockingState.extend, hrI]
    rw [hst'eq] at hsub
    exact havoid zDom ⟨r, hrI⟩ (hsub hcz_mem)
  · by_cases hrj : r = j
    · have hr' : r ∈ st'.I := by
        rw [extend_I_eq]
        exact Finset.mem_insert.mpr (Or.inl hrj)
      have hsub := hz_pres ⟨r, hr'⟩
      have hst'eq : (st'.halfSets ⟨r, hr'⟩).1 = Pj.1 := by
        simp [st', BlockingState.extend, hrI]
      rw [hst'eq] at hsub
      have hmemP : ϕ.1 zDom ∈ Pj.1 := hsub (by simpa [r] using hcz_mem)
      have huse : ϕ.1 zDom ∈ useColors ϕ u j := by
        rw [mem_useColors]
        refine ⟨Pj.2.1 hmemP, zDom, ?_, rfl⟩
        exact SimpleGraph.mem_commonNeighborsOf.mp hz_nbr u
          (by rw [BlockingState.coe_extend_S]; exact Set.mem_insert u _)
      exact Finset.disjoint_left.mp hdisj huse hmemP
    · have hrnot : r ∉ st'.I := by
        rw [extend_I_eq, Finset.mem_insert]
        push Not
        exact ⟨hrj, hrI⟩
      have hsub := hz_blk r hrnot
      have huse' : ϕ.1 zDom ∈ useColors ϕ' z r := hsub (by simpa [r] using hcz_mem)
      rw [mem_useColors] at huse'
      obtain ⟨_, v, hadj_zv, hfeq⟩ := huse'
      have hadj_ind : (G.induce (layerDom G label st.S st.I : Set V)).Adj (emb v) zDom :=
        hadj_zv.symm
      exact ϕ.1.valid hadj_ind hfeq

/-- If $u$ is surrounded at $(S, I, \mathbf{P}_I)$ and $\phi$ avoids $\mathbf{P}_I$, then
$|\mathrm{Use}_j^\phi(u, S, I)| \ge \lfloor k_j^2 / 2 \rfloor + 1$ for every $j \notin I$. -/
theorem half_sq_add_one_le_card_useColors {V : Type*} [Fintype V] {q : ℕ} {k : Fin q → ℕ}
    {G : SimpleGraph V} {L_part : V → (i : Fin q) → PoolList k i}
    {label : V → Finset (Fin q)} {st : BlockingState V k} {u : V}
    (hsurr : IsSurroundedAt G L_part label st u)
    {ϕ : LayerColoring G L_part label st.S st.I}
    (havoid : AvoidsPools st.halfSets ϕ) {j : Fin q} (hj : j ∉ st.I) :
    k j ^ 2 / 2 + 1 ≤ (useColors ϕ u j).card := by
  by_contra! hlt
  let comp : Finset (PoolColor k) := colorPool k j \ useColors ϕ u j
  have hsub_use : useColors ϕ u j ⊆ colorPool k j := useColors_subset_colorPool ϕ u j
  have hcomp_card : (k j ^ 2 + 1) / 2 ≤ comp.card := by
    have hcard_eq : comp.card = k j ^ 2 - (useColors ϕ u j).card := by
      rw [Finset.card_sdiff_of_subset hsub_use, card_colorPool]
    omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hcomp_card
  let Pj : HalfSet k j := ⟨P, hPsub.trans Finset.sdiff_subset, hPcard⟩
  obtain ⟨c, hc⟩ := useColors_meets_halfSet_of_isSurroundedAt hsurr havoid hj Pj
  rw [Finset.mem_inter] at hc
  have hmem_comp := hPsub hc.2
  exact (Finset.mem_sdiff.mp hmem_comp).2 hc.1

end StatesAndEvents

end Papers.arxiv_2608_16740
