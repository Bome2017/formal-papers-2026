module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import Papers.arxiv_2610_09810.Defs

/-!
# Combinatorial Norms, Banach Spaces, Projections, and Classical Embeddings

This module formalizes the combinatorial Banach spaces `FIN(ℱ)` and `EXH(ℱ)` of Section 2.4 and
the continuous injections of Section 1.2 of Jacek Gulgowski and Paweł Sawicki,
*Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`).

## Main declarations

* **Combinatorial norms & memberships (§2.4)**: `combExtNorm`, `combNorm`, `MemCombFin`,
  `MemCombExh`.
* **Bundled Banach spaces & projections (§2.4)**: `CombFin`, `CombExh`, `combExhToCombFinLI`,
  `combFinPrefix`, `combFinTail`, `combExhPrefix`, `combExhTail`.
* **Finite-subfamily seminorms & classical embeddings (§1.2, §2.4, §4)**: `CombFinSubfamily`,
  `combFinSeminorm`, `combExhSeminorm`, `l1ToCombFinCLM`, `combFinToLInftyCLM`,
  `l1ToCombExhCLM`, and `combExhToC0CLM`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`):
  - Section 1.2 (lines 96–103): continuous inclusions `ℓ¹ ↪ FIN(ℱ) ↪ ℓ^∞` and
    `ℓ¹ ↪ EXH(ℱ) ↪ c₀`.
  - Section 2.4 (lines 256–285): `‖x‖_ℱ`, `FIN(ℱ)`, `EXH(ℱ)`, completeness, and prefix/tail
    projections `P_n`, `Q_n`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2610_09810

private theorem tendsto_finset_sum_ennreal {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    {l : Filter α} {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))


private theorem seq_eq_indicator_Iic_add_Ici (N : ℕ) (x : ℕ → ℝ) :
    x = (Set.Iic N).indicator x + (Set.Ici (N + 1)).indicator x := by
  ext k; classical
  by_cases hk : k ≤ N
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hk, show ¬ N + 1 ≤ k by omega]
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem, hk, show N + 1 ≤ k by omega]

/-! ### Section 3: Combinatorial norm and Banach spaces `CombFin ℱ`, `CombExh ℱ` (§2.4) -/

section CombinatorialNorm

/-- The extended combinatorial norm `‖x‖_ℱ = sup_{F ∈ ℱ} ∑_{k ∈ F} |x_k|` on `ℕ → ℝ`. -/
noncomputable def combExtNorm (ℱ : CoveringFamily) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖x k‖ₑ

theorem combExtNorm_def (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    combExtNorm ℱ x = ⨆ F : ℱ, ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖x k‖ₑ := by
  rfl

theorem sum_le_combExtNorm (ℱ : CoveringFamily) {F : Set ℕ} (hF : F ∈ ℱ) (x : ℕ → ℝ) :
    ∑ k ∈ (ℱ.finite_of_mem hF).toFinset, ‖x k‖ₑ ≤ combExtNorm ℱ x :=
  le_iSup (fun G : ℱ ↦ ∑ k ∈ (ℱ.finite_of_mem G.2).toFinset, ‖x k‖ₑ) ⟨F, hF⟩

theorem finset_sum_le_combExtNorm (ℱ : CoveringFamily) {F : Finset ℕ} (hF : (F : Set ℕ) ∈ ℱ)
    (x : ℕ → ℝ) : ∑ k ∈ F, ‖x k‖ₑ ≤ combExtNorm ℱ x := by
  have hsub : (ℱ.finite_of_mem hF).toFinset = F := by ext k; simp
  exact hsub ▸ sum_le_combExtNorm ℱ hF x

theorem combExtNorm_le_iff {ℱ : CoveringFamily} {x : ℕ → ℝ} {C : ℝ≥0∞} :
    combExtNorm ℱ x ≤ C ↔ ∀ F : ℱ, (∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖x k‖ₑ) ≤ C :=
  iSup_le_iff

@[simp] theorem combExtNorm_zero (ℱ : CoveringFamily) : combExtNorm ℱ 0 = 0 := by simp [combExtNorm]

@[simp] theorem combExtNorm_neg (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    combExtNorm ℱ (-x) = combExtNorm ℱ x := by simp [combExtNorm]

theorem combExtNorm_smul (ℱ : CoveringFamily) (c : ℝ) (x : ℕ → ℝ) :
    combExtNorm ℱ (c • x) = ‖c‖ₑ * combExtNorm ℱ x := by
  simp only [combExtNorm, Pi.smul_apply, smul_eq_mul, eNorm_mul, ← Finset.mul_sum, ENNReal.mul_iSup]

theorem combExtNorm_add_le (ℱ : CoveringFamily) (x y : ℕ → ℝ) :
    combExtNorm ℱ (x + y) ≤ combExtNorm ℱ x + combExtNorm ℱ y := by
  refine combExtNorm_le_iff.2 fun F ↦ ?_
  calc ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖x k + y k‖ₑ
      ≤ ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, (‖x k‖ₑ + ‖y k‖ₑ) :=
        Finset.sum_le_sum fun _ _ ↦ eNorm_add_le _ _
    _ = (∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖x k‖ₑ) +
          ∑ k ∈ (ℱ.finite_of_mem F.2).toFinset, ‖y k‖ₑ := Finset.sum_add_distrib
    _ ≤ combExtNorm ℱ x + combExtNorm ℱ y :=
        add_le_add (sum_le_combExtNorm ℱ F.2 x) (sum_le_combExtNorm ℱ F.2 y)

theorem combExtNorm_mono_enorm (ℱ : CoveringFamily) {x y : ℕ → ℝ}
    (hxy : ∀ n, ‖x n‖ₑ ≤ ‖y n‖ₑ) : combExtNorm ℱ x ≤ combExtNorm ℱ y :=
  combExtNorm_le_iff.2 fun F ↦
    (Finset.sum_le_sum fun k _ ↦ hxy k).trans (sum_le_combExtNorm ℱ F.2 y)

theorem combExtNorm_indicator_le (ℱ : CoveringFamily) (S : Set ℕ) (x : ℕ → ℝ) :
    combExtNorm ℱ (S.indicator x) ≤ combExtNorm ℱ x :=
  combExtNorm_mono_enorm ℱ fun n ↦ by
    classical
    by_cases hn : n ∈ S <;> simp [hn]

/-- Every coordinate enorm `‖x n‖ₑ` is bounded by `combExtNorm ℱ x`. -/
theorem enorm_apply_le_combExtNorm (ℱ : CoveringFamily) (x : ℕ → ℝ) (n : ℕ) :
    ‖x n‖ₑ ≤ combExtNorm ℱ x := by
  obtain ⟨F, hF, hn⟩ := ℱ.exists_mem n
  exact (Finset.single_le_sum (fun _ _ ↦ zero_le)
    ((ℱ.finite_of_mem hF).mem_toFinset.2 hn)).trans (sum_le_combExtNorm ℱ hF x)

@[simp]
theorem combExtNorm_eq_zero_iff (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    combExtNorm ℱ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ funext fun n ↦
    eNorm_eq_zero.1 (le_antisymm (h ▸ enorm_apply_le_combExtNorm ℱ x n) zero_le),
   fun h ↦ by simp [h]⟩

theorem combExtNorm_le_tsum (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    combExtNorm ℱ x ≤ ∑' n : ℕ, ‖x n‖ₑ :=
  combExtNorm_le_iff.2 fun _ ↦ sum_le_tsum _

/-- `combExtNorm` is invariant under passing to the hereditary closure. -/
theorem combExtNorm_hereditaryClosure (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    combExtNorm (hereditaryClosure ℱ) x = combExtNorm ℱ x := by
  refine le_antisymm (combExtNorm_le_iff.2 fun G ↦ ?_) (combExtNorm_le_iff.2 fun F ↦ ?_)
  · obtain ⟨F, hF, hGF⟩ := mem_hereditaryClosure_iff.1 G.2
    have hsub : ((hereditaryClosure ℱ).finite_of_mem G.2).toFinset ⊆
        (ℱ.finite_of_mem hF).toFinset := fun k hk ↦ by
      rw [Set.Finite.mem_toFinset] at hk ⊢; exact hGF hk
    exact (Finset.sum_le_sum_of_subset hsub).trans (sum_le_combExtNorm ℱ hF x)
  · have hF' : F.1 ∈ hereditaryClosure ℱ := subset_hereditaryClosure ℱ F.2
    have hsub : (ℱ.finite_of_mem F.2).toFinset =
        ((hereditaryClosure ℱ).finite_of_mem hF').toFinset := by ext k; simp
    exact hsub ▸ sum_le_combExtNorm (hereditaryClosure ℱ) hF' x

/-- Real-valued combinatorial norm `(combExtNorm ℱ x).toReal`. -/
noncomputable def combNorm (ℱ : CoveringFamily) (x : ℕ → ℝ) : ℝ := (combExtNorm ℱ x).toReal

theorem combNorm_def (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    combNorm ℱ x = (combExtNorm ℱ x).toReal := by
  rfl

/-- Membership in `FIN(ℱ)`: sequences with finite extended combinatorial norm. -/
def MemCombFin (ℱ : CoveringFamily) (x : ℕ → ℝ) : Prop := combExtNorm ℱ x < ⊤

theorem memCombFin_def (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    MemCombFin ℱ x ↔ combExtNorm ℱ x < ⊤ := Iff.rfl

/-- Membership in `EXH(ℱ)`: sequences whose tail combinatorial norms converge to `0`. -/
def MemCombExh (ℱ : CoveringFamily) (x : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ combExtNorm ℱ ((Set.Ici (n + 1)).indicator x)) atTop (𝓝 0)

theorem memCombExh_def (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    MemCombExh ℱ x ↔
      Tendsto (fun n : ℕ ↦ combExtNorm ℱ ((Set.Ici (n + 1)).indicator x)) atTop (𝓝 0) :=
  Iff.rfl

theorem MemCombExh.zero (ℱ : CoveringFamily) : MemCombExh ℱ 0 := by simp [MemCombExh]

theorem MemCombExh.add {ℱ : CoveringFamily} {x y : ℕ → ℝ}
    (hx : MemCombExh ℱ x) (hy : MemCombExh ℱ y) : MemCombExh ℱ (x + y) := by
  have hadd : Tendsto (fun n : ℕ ↦ combExtNorm ℱ ((Set.Ici (n + 1)).indicator x) +
      combExtNorm ℱ ((Set.Ici (n + 1)).indicator y)) atTop (𝓝 (0 + 0)) :=
    Filter.Tendsto.add hx hy
  rw [zero_add] at hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hind : (Set.Ici (n + 1)).indicator (x + y) =
      (Set.Ici (n + 1)).indicator x + (Set.Ici (n + 1)).indicator y :=
    Set.indicator_add (Set.Ici (n + 1)) x y
  exact hind ▸ combExtNorm_add_le ℱ _ _

theorem MemCombExh.neg {ℱ : CoveringFamily} {x : ℕ → ℝ} (hx : MemCombExh ℱ x) :
    MemCombExh ℱ (-x) :=
  hx.congr fun n ↦ by
    have hind : (Set.Ici (n + 1)).indicator (-x) = -((Set.Ici (n + 1)).indicator x) := by
      ext k
      classical
      by_cases hk : n + 1 ≤ k <;> simp [hk]
    rw [hind, combExtNorm_neg]

theorem MemCombExh.smul {ℱ : CoveringFamily} (c : ℝ) {x : ℕ → ℝ} (hx : MemCombExh ℱ x) :
    MemCombExh ℱ (c • x) := by
  have hmul : Tendsto (fun n : ℕ ↦ ‖c‖ₑ * combExtNorm ℱ ((Set.Ici (n + 1)).indicator x))
      atTop (𝓝 (‖c‖ₑ * 0)) := ENNReal.Tendsto.const_mul hx (Or.inr eNorm_ne_top)
  rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  have hind : (Set.Ici (n + 1)).indicator (c • x) = c • (Set.Ici (n + 1)).indicator x := by
    ext k
    classical
    by_cases hk : n + 1 ≤ k <;> simp [hk]
  rw [hind, combExtNorm_smul]

/-- Every sequence in `EXH(ℱ)` belongs to `FIN(ℱ)`. -/
theorem MemCombExh.memCombFin {ℱ : CoveringFamily} {x : ℕ → ℝ} (hx : MemCombExh ℱ x) :
    MemCombFin ℱ x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx (Iio_mem_nhds zero_lt_one))
  have htail : combExtNorm ℱ ((Set.Ici (N + 1)).indicator x) < ⊤ :=
    (hN N le_rfl).trans ENNReal.one_lt_top
  have hpref_lt : combExtNorm ℱ ((Set.Iic N).indicator x) < ⊤ := by
    have hbd : combExtNorm ℱ ((Set.Iic N).indicator x) ≤ ∑ k ∈ Finset.range (N + 1), ‖x k‖ₑ := by
      refine (combExtNorm_le_tsum ℱ _).trans_eq ?_
      rw [tsum_eq_sum (s := Finset.range (N + 1))]
      · exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Set.indicator_of_mem (Nat.le_of_lt_succ (Finset.mem_range.1 hk))]
      · intro k hk
        have hnot : k ∉ Set.Iic N := fun h ↦ hk (Finset.mem_range.2 (Nat.lt_succ_of_le h))
        rw [Set.indicator_of_notMem hnot, eNorm_zero]
    exact hbd.trans_lt (ENNReal.sum_lt_top.2 fun _ _ ↦ eNorm_lt_top)
  rw [memCombFin_def, seq_eq_indicator_Iic_add_Ici N x]
  exact (combExtNorm_add_le ℱ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hpref_lt, htail⟩)

/-- Characterization of `MemCombExh` via finiteness of `combExtNorm` and `combNorm` convergence
of tails to `0` (guarding `ENNReal.toReal ⊤ = 0`). -/
theorem memCombExh_iff_tendsto_combNorm (ℱ : CoveringFamily) (x : ℕ → ℝ) :
    MemCombExh ℱ x ↔
      MemCombFin ℱ x ∧
        Tendsto (fun n : ℕ ↦ combNorm ℱ ((Set.Ici (n + 1)).indicator x)) atTop (𝓝 0) := by
  constructor
  · intro hx
    refine ⟨hx.memCombFin, ?_⟩
    exact (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hx |>.congr fun _ ↦
      rfl
  · rintro ⟨hxfin, ht⟩
    have ht_ofReal := (ENNReal.continuous_ofReal.tendsto 0).comp ht
    rw [ENNReal.ofReal_zero] at ht_ofReal
    refine ht_ofReal.congr fun n ↦ ?_
    have hntop : combExtNorm ℱ ((Set.Ici (n + 1)).indicator x) ≠ ⊤ :=
      ((combExtNorm_indicator_le ℱ _ x).trans_lt hxfin).ne
    simp [combNorm, ENNReal.ofReal_toReal hntop]

/-- Two covering families with the same hereditary closure define the same exhaustive space
`EXH`. -/
theorem memCombExh_congr_hereditaryClosure {ℱ 𝒢 : CoveringFamily}
    (h : hereditaryClosure ℱ = hereditaryClosure 𝒢) (x : ℕ → ℝ) :
    MemCombExh ℱ x = MemCombExh 𝒢 x := by
  have hnorm : ∀ y : ℕ → ℝ, combExtNorm ℱ y = combExtNorm 𝒢 y := fun y ↦ by
    rw [← combExtNorm_hereditaryClosure ℱ y, h, combExtNorm_hereditaryClosure 𝒢 y]
  simp only [MemCombExh, hnorm]

end CombinatorialNorm

/-! ### Section 4: Bundled Banach spaces `CombFin ℱ` and `CombExh ℱ` -/

/-- The Banach space `FIN(ℱ)` of real sequences with finite combinatorial norm. -/
structure CombFin (ℱ : CoveringFamily) where
  /-- The underlying real sequence. -/
  toFun : ℕ → ℝ
  /-- Finiteness of the extended combinatorial norm. -/
  memCombFin' : MemCombFin ℱ toFun

namespace CombFin

variable {ℱ : CoveringFamily}

instance : FunLike (CombFin ℱ) ℕ ℝ where
  coe := CombFin.toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Coordinatewise extensionality for `CombFin ℱ`. -/
@[ext] theorem ext {x y : CombFin ℱ} (h : ∀ n, x n = y n) : x = y := DFunLike.ext x y h

@[simp] theorem coe_mk (f : ℕ → ℝ) (hf : MemCombFin ℱ f) : ⇑(⟨f, hf⟩ : CombFin ℱ) = f := rfl

instance : Zero (CombFin ℱ) := ⟨⟨0, by simp [MemCombFin]⟩⟩
instance : Add (CombFin ℱ) := ⟨fun x y ↦ ⟨fun n ↦ x.toFun n + y.toFun n, by
  rw [memCombFin_def]; exact (combExtNorm_add_le ℱ x.toFun y.toFun).trans_lt
    (ENNReal.add_lt_top.2 ⟨x.memCombFin', y.memCombFin'⟩)⟩⟩
instance : Neg (CombFin ℱ) := ⟨fun x ↦ ⟨fun n ↦ -x.toFun n, by
  rw [memCombFin_def, show (fun n ↦ -x.toFun n) = -x.toFun from rfl, combExtNorm_neg]
  exact x.memCombFin'⟩⟩
instance : Sub (CombFin ℱ) := ⟨fun x y ↦ ⟨fun n ↦ x.toFun n - y.toFun n, by
  have hsub : (fun n ↦ x.toFun n - y.toFun n) = x.toFun + -y.toFun := by
    ext n; simp [sub_eq_add_neg]
  rw [memCombFin_def, hsub]
  refine (combExtNorm_add_le ℱ x.toFun (-y.toFun)).trans_lt ?_
  rw [combExtNorm_neg]; exact ENNReal.add_lt_top.2 ⟨x.memCombFin', y.memCombFin'⟩⟩⟩
instance : SMul ℝ (CombFin ℱ) := ⟨fun c x ↦ ⟨fun n ↦ c * x.toFun n, by
  rw [memCombFin_def, show (fun n ↦ c * x.toFun n) = c • x.toFun from rfl, combExtNorm_smul]
  exact ENNReal.mul_lt_top eNorm_lt_top x.memCombFin'⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : CombFin ℱ) n = 0 := rfl
@[simp] theorem add_apply (x y : CombFin ℱ) (n : ℕ) : (x + y) n = x n + y n := rfl
@[simp] theorem neg_apply (x : CombFin ℱ) (n : ℕ) : (-x) n = -x n := rfl
@[simp] theorem sub_apply (x y : CombFin ℱ) (n : ℕ) : (x - y) n = x n - y n := rfl
@[simp] theorem smul_apply (c : ℝ) (x : CombFin ℱ) (n : ℕ) : (c • x) n = c * x n := rfl

instance : AddCommGroup (CombFin ℱ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (CombFin ℱ) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

@[simp]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CombFin ℱ) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

noncomputable instance : Norm (CombFin ℱ) := ⟨fun x ↦ combNorm ℱ x⟩

theorem norm_def (x : CombFin ℱ) : ‖x‖ = combNorm ℱ x := rfl

noncomputable instance : NormedAddCommGroup (CombFin ℱ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, combNorm, show (⇑(0 : CombFin ℱ) : ℕ → ℝ) = 0 from rfl, combExtNorm_zero]
        simp
      add_le' := fun x y ↦ by
        simp only [norm_def, combNorm]
        exact (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨x.memCombFin'.ne, y.memCombFin'.ne⟩)
          (combExtNorm_add_le ℱ x y)).trans_eq
          (ENNReal.toReal_add x.memCombFin'.ne y.memCombFin'.ne)
      neg' := fun x ↦ by
        simp only [norm_def, combNorm]
        rw [show (⇑(-x) : ℕ → ℝ) = -⇑x from rfl, combExtNorm_neg]
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        rw [norm_def, combNorm] at hx
        have h0 : combExtNorm ℱ x = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right x.memCombFin'.ne
        exact ext fun n ↦ by simpa using congrFun ((combExtNorm_eq_zero_iff ℱ x).1 h0) n }

theorem enorm_eq_combExtNorm (x : CombFin ℱ) : ‖x‖ₑ = combExtNorm ℱ x := by
  rw [← ofReal_norm, norm_def, combNorm]
  exact ENNReal.ofReal_toReal x.memCombFin'.ne

noncomputable instance : NormedSpace ℝ (CombFin ℱ) where
  norm_smul_le c x := by
    simp only [norm_def, combNorm]
    rw [show (⇑(c • x) : ℕ → ℝ) = c • ⇑x by ext n; exact smul_apply c x n,
      combExtNorm_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Every coordinate `‖x n‖` is bounded by `‖x‖`. -/
theorem coord_norm_le_norm (x : CombFin ℱ) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := by
  rw [← toReal_eNorm, norm_def, combNorm]
  exact ENNReal.toReal_mono x.memCombFin'.ne (enorm_apply_le_combExtNorm ℱ x n)

/-- Completeness of the Banach space `CombFin ℱ`. -/
instance : CompleteSpace (CombFin ℱ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord (n : ℕ) : ∃ l : ℝ, Tendsto (fun a ↦ u a n) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <|
      (show LipschitzWith 1 (fun z : CombFin ℱ ↦ z n) from fun x y ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (sub_apply x y n ▸ coord_norm_le_norm (x - y) n))
      |>.uniformContinuous.comp_cauchySeq hu
  choose x hx using hcoord
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∃ A : ℕ, ∀ a ≥ A, combExtNorm ℱ (x - ⇑(u a)) ≤ ENNReal.ofReal ε := by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨A, fun a ha ↦ combExtNorm_le_iff.2 fun F ↦ ?_⟩
    let s : Finset ℕ := (ℱ.finite_of_mem F.2).toFinset
    have ht : Tendsto (fun b ↦ ∑ k ∈ s, ‖u b k - u a k‖ₑ) atTop
        (𝓝 (∑ k ∈ s, ‖x k - u a k‖ₑ)) :=
      tendsto_finset_sum_ennreal s fun k _ ↦ ((hx k).sub tendsto_const_nhds).eNorm
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop A] with b hb
    calc ∑ k ∈ s, ‖u b k - u a k‖ₑ
        ≤ combExtNorm ℱ ⇑(u b - u a) := sum_le_combExtNorm ℱ F.2 _
      _ = ‖u b - u a‖ₑ := (enorm_eq_combExtNorm (u b - u a)).symm
      _ ≤ ENNReal.ofReal ε := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (dist_eq_norm (u b) (u a) ▸ (hA b hb a ha).le)
  obtain ⟨A₀, hA₀⟩ := htail 1 zero_lt_one
  have hxmem : MemCombFin ℱ x := by
    rw [memCombFin_def, show x = (x - ⇑(u A₀)) + ⇑(u A₀) by ext n; simp]
    exact (combExtNorm_add_le ℱ _ _).trans_lt
      (ENNReal.add_lt_top.2 ⟨(hA₀ A₀ le_rfl).trans_lt ENNReal.ofReal_lt_top, (u A₀).memCombFin'⟩)
  refine ⟨⟨x, hxmem⟩, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨A, hA⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨A, fun a ha ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def, combNorm,
    show ⇑((⟨x, hxmem⟩ : CombFin ℱ) - u a) = x - ⇑(u a) by ext n; rfl]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hA a ha)).trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos hε).le]; linarith)

end CombFin

/-- The combinatorial Banach space `EXH(ℱ)` of sequences whose tail combinatorial norms
converge to `0`. -/
structure CombExh (ℱ : CoveringFamily) where
  /-- The underlying real sequence. -/
  toFun : ℕ → ℝ
  /-- Tail exhaustion property in `combExtNorm ℱ`. -/
  memCombExh' : MemCombExh ℱ toFun

namespace CombExh

variable {ℱ : CoveringFamily}

instance : FunLike (CombExh ℱ) ℕ ℝ where
  coe := CombExh.toFun
  coe_injective x y h := by cases x; cases y; congr

/-- Coordinatewise extensionality for `CombExh ℱ`. -/
@[ext] theorem ext {x y : CombExh ℱ} (h : ∀ n, x n = y n) : x = y := DFunLike.ext x y h

@[simp] theorem coe_mk (f : ℕ → ℝ) (hf : MemCombExh ℱ f) : ⇑(⟨f, hf⟩ : CombExh ℱ) = f := rfl

instance : Zero (CombExh ℱ) := ⟨⟨0, MemCombExh.zero ℱ⟩⟩
instance : Add (CombExh ℱ) :=
  ⟨fun x y ↦ ⟨fun n ↦ x.toFun n + y.toFun n, x.memCombExh'.add y.memCombExh'⟩⟩
instance : Neg (CombExh ℱ) :=
  ⟨fun x ↦ ⟨fun n ↦ -x.toFun n, x.memCombExh'.neg⟩⟩
instance : Sub (CombExh ℱ) := ⟨fun x y ↦ ⟨fun n ↦ x.toFun n - y.toFun n, by
  have hsub : (fun n ↦ x.toFun n - y.toFun n) = x.toFun + -y.toFun := by
    ext n; simp [sub_eq_add_neg]
  rw [hsub]; exact x.memCombExh'.add y.memCombExh'.neg⟩⟩
instance : SMul ℝ (CombExh ℱ) :=
  ⟨fun c x ↦ ⟨fun n ↦ c * x.toFun n, x.memCombExh'.smul c⟩⟩

@[simp] theorem zero_apply (n : ℕ) : (0 : CombExh ℱ) n = 0 := rfl
@[simp] theorem add_apply (x y : CombExh ℱ) (n : ℕ) : (x + y) n = x n + y n := rfl
@[simp] theorem neg_apply (x : CombExh ℱ) (n : ℕ) : (-x) n = -x n := rfl
@[simp] theorem sub_apply (x y : CombExh ℱ) (n : ℕ) : (x - y) n = x n - y n := rfl
@[simp] theorem smul_apply (c : ℝ) (x : CombExh ℱ) (n : ℕ) : (c • x) n = c * x n := rfl

instance : AddCommGroup (CombExh ℱ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (CombExh ℱ) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

@[simp]
theorem finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → CombExh ℱ) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

noncomputable instance : Norm (CombExh ℱ) := ⟨fun x ↦ combNorm ℱ x⟩

theorem norm_def (x : CombExh ℱ) : ‖x‖ = combNorm ℱ x := rfl

noncomputable instance : NormedAddCommGroup (CombExh ℱ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, combNorm, show (⇑(0 : CombExh ℱ) : ℕ → ℝ) = 0 from rfl, combExtNorm_zero]
        simp
      add_le' := fun x y ↦ by
        simp only [norm_def, combNorm]
        exact (ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨x.memCombExh'.memCombFin.ne, y.memCombExh'.memCombFin.ne⟩)
          (combExtNorm_add_le ℱ x y)).trans_eq
          (ENNReal.toReal_add x.memCombExh'.memCombFin.ne y.memCombExh'.memCombFin.ne)
      neg' := fun x ↦ by
        simp only [norm_def, combNorm]
        rw [show (⇑(-x) : ℕ → ℝ) = -⇑x from rfl, combExtNorm_neg]
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        rw [norm_def, combNorm] at hx
        have h0 : combExtNorm ℱ x = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hx).resolve_right x.memCombExh'.memCombFin.ne
        exact ext fun n ↦ by simpa using congrFun ((combExtNorm_eq_zero_iff ℱ x).1 h0) n }

theorem enorm_eq_combExtNorm (x : CombExh ℱ) : ‖x‖ₑ = combExtNorm ℱ x := by
  rw [← ofReal_norm, norm_def, combNorm]
  exact ENNReal.ofReal_toReal x.memCombExh'.memCombFin.ne

noncomputable instance : NormedSpace ℝ (CombExh ℱ) where
  norm_smul_le c x := by
    simp only [norm_def, combNorm]
    rw [show (⇑(c • x) : ℕ → ℝ) = c • ⇑x by ext n; exact smul_apply c x n,
      combExtNorm_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Every coordinate `‖x n‖` is bounded by `‖x‖`. -/
theorem coord_norm_le_norm (x : CombExh ℱ) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := by
  rw [← toReal_eNorm, norm_def, combNorm]
  exact ENNReal.toReal_mono x.memCombExh'.memCombFin.ne (enorm_apply_le_combExtNorm ℱ x n)

end CombExh

section CombOpsAndEmbeddings

variable (ℱ : CoveringFamily)

/-- Isometric linear inclusion `CombExh ℱ →ₗᵢ[ℝ] CombFin ℱ`. -/
def combExhToCombFinLI : CombExh ℱ →ₗᵢ[ℝ] CombFin ℱ where
  toFun x := ⟨x, x.memCombExh'.memCombFin⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem combExhToCombFinLI_apply (x : CombExh ℱ) (n : ℕ) :
    combExhToCombFinLI ℱ x n = x n := by
  rfl

/-- Completeness of `CombExh ℱ`, proved as a closed isometric subspace of `CombFin ℱ`. -/
instance CombExh.instCompleteSpace : CompleteSpace (CombExh ℱ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : CauchySeq (fun n ↦ combExhToCombFinLI ℱ (u n)) :=
    (combExhToCombFinLI ℱ).isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxexh : MemCombExh ℱ x := by
    rw [memCombExh_iff_tendsto_combNorm]
    refine ⟨x.memCombFin', Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hx (ε / 2) (half_pos hε)
    have hkx : ‖x - combExhToCombFinLI ℱ (u k)‖ < ε / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact hk k le_rfl
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
      ((memCombExh_iff_tendsto_combNorm ℱ (u k)).1 (u k).memCombExh').2 (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : combNorm ℱ ((Set.Ici (n + 1)).indicator (x - ⇑(u k))) ≤
        ‖x - combExhToCombFinLI ℱ (u k)‖ := by
      rw [CombFin.norm_def, combNorm, combNorm]
      exact ENNReal.toReal_mono (x - combExhToCombFinLI ℱ (u k)).memCombFin'.ne
        (combExtNorm_indicator_le ℱ _ _)
    have h2 : combNorm ℱ ((Set.Ici (n + 1)).indicator ⇑(u k)) < ε / 2 := by
      have hnt := hN n hn
      rwa [dist_zero_right, combNorm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← combNorm] at hnt
    have hsplit : (Set.Ici (n + 1)).indicator ⇑x =
        (Set.Ici (n + 1)).indicator (⇑x - ⇑(u k)) + (Set.Ici (n + 1)).indicator ⇑(u k) := by
      ext m
      classical
      by_cases hm : m ∈ Set.Ici (n + 1) <;> simp [hm]
    have hnt1 : combExtNorm ℱ ((Set.Ici (n + 1)).indicator (⇑x - ⇑(u k))) ≠ ⊤ :=
      ((combExtNorm_indicator_le ℱ _ _).trans_lt (x - combExhToCombFinLI ℱ (u k)).memCombFin').ne
    have hnt2 : combExtNorm ℱ ((Set.Ici (n + 1)).indicator ⇑(u k)) ≠ ⊤ :=
      ((combExtNorm_indicator_le ℱ _ _).trans_lt (u k).memCombExh'.memCombFin).ne
    have hle_real : combNorm ℱ ((Set.Ici (n + 1)).indicator ⇑x) ≤
        combNorm ℱ ((Set.Ici (n + 1)).indicator (⇑x - ⇑(u k))) +
          combNorm ℱ ((Set.Ici (n + 1)).indicator ⇑(u k)) := by
      rw [combNorm, combNorm, combNorm, ← ENNReal.toReal_add hnt1 hnt2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hnt1, hnt2⟩)
        (hsplit ▸ combExtNorm_add_le ℱ _ _)
    rw [dist_zero_right, combNorm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← combNorm]
    linarith
  refine ⟨⟨x, hxexh⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rwa [dist_eq_norm, show combExhToCombFinLI ℱ (u n) - x =
    combExhToCombFinLI ℱ (u n - ⟨x, hxexh⟩) from rfl,
    (combExhToCombFinLI ℱ).norm_map, ← dist_eq_norm] at h1

private theorem indicator_add_apply (S : Set ℕ) (x y : ℕ → ℝ) (k : ℕ) :
    S.indicator (x + y) k = S.indicator x k + S.indicator y k :=
  congrFun (Set.indicator_add S x y) k

private theorem indicator_const_smul_apply (S : Set ℕ) (c : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    S.indicator (c • x) k = c * S.indicator x k := by
  classical
  by_cases hk : k ∈ S <;> simp [hk]

/-- Prefix projection `combFinPrefix ℱ n` on `CombFin ℱ`, keeping coordinates `k ≤ n`. -/
noncomputable def combFinPrefix (n : ℕ) : CombFin ℱ →L[ℝ] CombFin ℱ :=
  LinearMap.mkContinuous
    { toFun x := ⟨(Set.Iic n).indicator x, (combExtNorm_indicator_le ℱ _ x).trans_lt x.memCombFin'⟩
      map_add' x y := CombFin.ext (indicator_add_apply (Set.Iic n) x y)
      map_smul' c x := CombFin.ext (indicator_const_smul_apply (Set.Iic n) c x) } 1
    fun x ↦ by
      rw [one_mul, CombFin.norm_def, CombFin.norm_def, combNorm, combNorm]
      exact ENNReal.toReal_mono x.memCombFin'.ne (combExtNorm_indicator_le ℱ _ x)

@[simp] theorem combFinPrefix_apply (n : ℕ) (x : CombFin ℱ) (k : ℕ) :
    combFinPrefix ℱ n x k = (Set.Iic n).indicator x k := by
  change (⟨(Set.Iic n).indicator x, _⟩ : CombFin ℱ) k = _; rfl

/-- Tail projection `combFinTail ℱ n` on `CombFin ℱ`, keeping coordinates `k ≥ n + 1`. -/
noncomputable def combFinTail (n : ℕ) : CombFin ℱ →L[ℝ] CombFin ℱ :=
  LinearMap.mkContinuous
    { toFun x := ⟨(Set.Ici (n + 1)).indicator x,
        (combExtNorm_indicator_le ℱ _ x).trans_lt x.memCombFin'⟩
      map_add' x y := CombFin.ext (indicator_add_apply (Set.Ici (n + 1)) x y)
      map_smul' c x := CombFin.ext (indicator_const_smul_apply (Set.Ici (n + 1)) c x) } 1
    fun x ↦ by
      rw [one_mul, CombFin.norm_def, CombFin.norm_def, combNorm, combNorm]
      exact ENNReal.toReal_mono x.memCombFin'.ne (combExtNorm_indicator_le ℱ _ x)

@[simp] theorem combFinTail_apply (n : ℕ) (x : CombFin ℱ) (k : ℕ) :
    combFinTail ℱ n x k = (Set.Ici (n + 1)).indicator x k := by
  change (⟨(Set.Ici (n + 1)).indicator x, _⟩ : CombFin ℱ) k = _; rfl

theorem combFinPrefix_add_combFinTail (n : ℕ) :
    combFinPrefix ℱ n + combFinTail ℱ n = ContinuousLinearMap.id ℝ (CombFin ℱ) := by
  ext x k; exact (congrFun (seq_eq_indicator_Iic_add_Ici n x) k).symm

private theorem memCombExh_indicator_Iic (n : ℕ) (x : ℕ → ℝ) :
    MemCombExh ℱ ((Set.Iic n).indicator x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  have hzero : (Set.Ici (m + 1)).indicator ((Set.Iic n).indicator x) = 0 := by
    ext k; classical
    by_cases h1 : m + 1 ≤ k
    · simp [h1, show ¬ k ≤ n by omega]
    · simp [h1]
  rw [hzero, combExtNorm_zero]

private theorem memCombExh_indicator_Ici (n : ℕ) {x : ℕ → ℝ} (hx : MemCombExh ℱ x) :
    MemCombExh ℱ ((Set.Ici (n + 1)).indicator x) := by
  refine hx.congr' ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  congr 1; ext k; classical
  by_cases h1 : m + 1 ≤ k
  · simp [h1, show n + 1 ≤ k by omega]
  · simp [h1]

/-- Prefix projection `combExhPrefix ℱ n` on `CombExh ℱ`, keeping coordinates `k ≤ n`. -/
noncomputable def combExhPrefix (n : ℕ) : CombExh ℱ →L[ℝ] CombExh ℱ :=
  LinearMap.mkContinuous
    { toFun x := ⟨(Set.Iic n).indicator x, memCombExh_indicator_Iic ℱ n x⟩
      map_add' x y := CombExh.ext (indicator_add_apply (Set.Iic n) x y)
      map_smul' c x := CombExh.ext (indicator_const_smul_apply (Set.Iic n) c x) } 1
    fun x ↦ by
      rw [one_mul, CombExh.norm_def, CombExh.norm_def, combNorm, combNorm]
      exact ENNReal.toReal_mono x.memCombExh'.memCombFin.ne (combExtNorm_indicator_le ℱ _ x)

@[simp] theorem combExhPrefix_apply (n : ℕ) (x : CombExh ℱ) (k : ℕ) :
    combExhPrefix ℱ n x k = (Set.Iic n).indicator x k := by
  change (⟨(Set.Iic n).indicator x, _⟩ : CombExh ℱ) k = _; rfl

/-- Tail projection `combExhTail ℱ n` on `CombExh ℱ`, keeping coordinates `k ≥ n + 1`. -/
noncomputable def combExhTail (n : ℕ) : CombExh ℱ →L[ℝ] CombExh ℱ :=
  LinearMap.mkContinuous
    { toFun x := ⟨(Set.Ici (n + 1)).indicator x, memCombExh_indicator_Ici ℱ n x.memCombExh'⟩
      map_add' x y := CombExh.ext (indicator_add_apply (Set.Ici (n + 1)) x y)
      map_smul' c x := CombExh.ext (indicator_const_smul_apply (Set.Ici (n + 1)) c x) } 1
    fun x ↦ by
      rw [one_mul, CombExh.norm_def, CombExh.norm_def, combNorm, combNorm]
      exact ENNReal.toReal_mono x.memCombExh'.memCombFin.ne (combExtNorm_indicator_le ℱ _ x)

@[simp] theorem combExhTail_apply (n : ℕ) (x : CombExh ℱ) (k : ℕ) :
    combExhTail ℱ n x k = (Set.Ici (n + 1)).indicator x k := by
  change (⟨(Set.Ici (n + 1)).indicator x, _⟩ : CombExh ℱ) k = _; rfl

theorem combExhPrefix_add_combExhTail (n : ℕ) :
    combExhPrefix ℱ n + combExhTail ℱ n = ContinuousLinearMap.id ℝ (CombExh ℱ) := by
  ext x k; exact (congrFun (seq_eq_indicator_Iic_add_Ici n x) k).symm

/-- In `CombExh ℱ`, every element is the norm limit of its prefix projections. -/
theorem tendsto_combExhPrefix (x : CombExh ℱ) :
    Tendsto (fun n ↦ combExhPrefix ℱ n x) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsub (n : ℕ) : combExhPrefix ℱ n x - x = -combExhTail ℱ n x := by
    have h := DFunLike.congr_fun (combExhPrefix_add_combExhTail ℱ n) x
    simp only [add_apply, ContinuousLinearMap.id_apply] at h
    exact sub_eq_iff_eq_add.2 (eq_neg_add_of_add_eq (by rwa [add_comm]))
  exact ((memCombExh_iff_tendsto_combNorm ℱ x).1 x.memCombExh').2.congr fun n ↦ by
    rw [hsub n, norm_neg, CombExh.norm_def]; rfl

/-- Finite subfamilies of `ℱ` indexing the defining family of seminorms on `CombFin ℱ` and
`CombExh ℱ`. -/
abbrev CombFinSubfamily (ℱ : CoveringFamily) : Type :=
  {ℬ : Finset (Finset ℕ) // ∀ F ∈ ℬ, (F : Set ℕ) ∈ ℱ}

instance : Nonempty (CombFinSubfamily ℱ) :=
  ⟨⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩⟩

private noncomputable def finSubfamilySeminormVal (ℬ : Finset (Finset ℕ)) (x : ℕ → ℝ) : ℝ :=
  ((ℬ.sup fun F ↦ ∑ k ∈ F, ‖x k‖₊ : ℝ≥0) : ℝ)

private theorem finSubfamilySeminormVal_add_le (ℬ : Finset (Finset ℕ)) (x y : ℕ → ℝ) :
    finSubfamilySeminormVal ℬ (x + y) ≤
      finSubfamilySeminormVal ℬ x + finSubfamilySeminormVal ℬ y := by
  simp only [finSubfamilySeminormVal, ← NNReal.coe_add, NNReal.coe_le_coe]
  refine Finset.sup_le fun F hF ↦ ?_
  calc ∑ k ∈ F, ‖x k + y k‖₊
      ≤ ∑ k ∈ F, (‖x k‖₊ + ‖y k‖₊) := Finset.sum_le_sum fun _ _ ↦ nnNorm_add_le _ _
    _ = (∑ k ∈ F, ‖x k‖₊) + ∑ k ∈ F, ‖y k‖₊ := Finset.sum_add_distrib
    _ ≤ (ℬ.sup fun G ↦ ∑ k ∈ G, ‖x k‖₊) + ℬ.sup fun G ↦ ∑ k ∈ G, ‖y k‖₊ :=
        add_le_add (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖x k‖₊) hF)
          (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖y k‖₊) hF)

private theorem finSubfamilySeminormVal_smul (ℬ : Finset (Finset ℕ)) (c : ℝ) (x : ℕ → ℝ) :
    finSubfamilySeminormVal ℬ (c • x) = ‖c‖ * finSubfamilySeminormVal ℬ x := by
  simp only [finSubfamilySeminormVal, ← coe_nnNorm, ← NNReal.coe_mul, NNReal.coe_inj]
  have hsum (F : Finset ℕ) : (∑ k ∈ F, ‖(c • x) k‖₊) = ‖c‖₊ * ∑ k ∈ F, ‖x k‖₊ := by
    simp [nnNorm_mul, Finset.mul_sum]
  simp_rw [hsum]
  refine le_antisymm (Finset.sup_le fun F hF ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup (f := fun G ↦ ∑ k ∈ G, ‖x k‖₊) hF) zero_le) ?_
  rcases eq_or_ne ‖c‖₊ 0 with hc | hc
  · simp [hc]
  · rw [← mul_le_mul_iff_right₀ (inv_pos.2 (pos_iff_ne_zero.2 hc)), inv_mul_cancel_left₀ hc]
    refine Finset.sup_le fun F hF ↦ ?_
    have hle := Finset.le_sup (f := fun G ↦ ‖c‖₊ * ∑ k ∈ G, ‖x k‖₊) hF
    calc ∑ k ∈ F, ‖x k‖₊ = ‖c‖₊⁻¹ * (‖c‖₊ * ∑ k ∈ F, ‖x k‖₊) := (inv_mul_cancel_left₀ hc _).symm
      _ ≤ ‖c‖₊⁻¹ * ℬ.sup fun G ↦ ‖c‖₊ * ∑ k ∈ G, ‖x k‖₊ := mul_le_mul_of_nonneg_left hle zero_le

/-- Finite-subfamily seminorm `p_ℬ(x) = sup_{F ∈ ℬ} ∑_{k ∈ F} |x_k|` on `CombFin ℱ`. -/
noncomputable def combFinSeminorm (ℬ : CombFinSubfamily ℱ) : Seminorm ℝ (CombFin ℱ) :=
  Seminorm.of (fun x ↦ finSubfamilySeminormVal ℬ.1 x)
    (fun x y ↦ finSubfamilySeminormVal_add_le ℬ.1 x y)
    (fun c x ↦ finSubfamilySeminormVal_smul ℬ.1 c x)

@[simp] theorem combFinSeminorm_apply (ℬ : CombFinSubfamily ℱ) (x : CombFin ℱ) :
    combFinSeminorm ℱ ℬ x = ((ℬ.1.sup fun F ↦ ∑ k ∈ F, ‖x k‖₊ : ℝ≥0) : ℝ) := by rfl

private theorem coe_nnnorm_finset_sum {x : ℕ → ℝ} (F : Finset ℕ) :
    (↑(∑ k ∈ F, ‖x k‖₊) : ℝ≥0∞) = ∑ k ∈ F, ‖x k‖ₑ := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.coe_add, ih,
      show (↑‖x a‖₊ : ℝ≥0∞) = ‖x a‖ₑ from rfl]

theorem combFinSeminorm_le_norm (ℬ : CombFinSubfamily ℱ) (x : CombFin ℱ) :
    combFinSeminorm ℱ ℬ x ≤ ‖x‖ := by
  have hxne : combExtNorm ℱ ⇑x ≠ ⊤ := x.memCombFin'.ne
  rw [combFinSeminorm_apply, CombFin.norm_def, combNorm,
    ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hxne, ENNReal.ofReal_coe_nnreal]
  let c : ℝ≥0 := (combExtNorm ℱ ⇑x).toNNReal
  have hc : (c : ℝ≥0∞) = combExtNorm ℱ ⇑x := ENNReal.coe_toNNReal hxne
  rw [← hc, ENNReal.coe_le_coe]
  refine Finset.sup_le fun F hF ↦ ?_
  rw [← ENNReal.coe_le_coe, hc, coe_nnnorm_finset_sum]
  exact finset_sum_le_combExtNorm ℱ (ℬ.2 F hF) x

/-- Condition (A1) for `combFinSeminorm ℱ`. -/
theorem norm_eq_iSup_combFinSeminorm (x : CombFin ℱ) :
    ‖x‖ = ⨆ ℬ : CombFinSubfamily ℱ, combFinSeminorm ℱ ℬ x := by
  have hxne : combExtNorm ℱ ⇑x ≠ ⊤ := x.memCombFin'.ne
  refine le_antisymm ?_ (ciSup_le fun ℬ ↦ combFinSeminorm_le_norm ℱ ℬ x)
  rw [CombFin.norm_def, combNorm, ← ENNReal.ofReal_le_ofReal_iff
    (Real.iSup_nonneg fun ℬ ↦ apply_nonneg (combFinSeminorm ℱ ℬ) x), ENNReal.ofReal_toReal hxne]
  refine combExtNorm_le_iff.2 fun F ↦ ?_
  let F₀ : Finset ℕ := (ℱ.finite_of_mem F.2).toFinset
  let ℬ : CombFinSubfamily ℱ := ⟨{F₀}, fun G hG ↦ by rw [Finset.mem_singleton.1 hG]; simp [F₀, F.2]⟩
  have hle : combFinSeminorm ℱ ℬ x ≤ ⨆ ℬ' : CombFinSubfamily ℱ, combFinSeminorm ℱ ℬ' x :=
    le_ciSup ⟨‖x‖, Set.forall_mem_range.2 fun ℬ' ↦ combFinSeminorm_le_norm ℱ ℬ' x⟩ ℬ
  have heq : (∑ k ∈ F₀, ‖x k‖ₑ) = ENNReal.ofReal (combFinSeminorm ℱ ℬ x) := by
    rw [combFinSeminorm_apply, ENNReal.ofReal_coe_nnreal]
    change ∑ k ∈ F₀, ‖x k‖ₑ = ↑(({F₀} : Finset (Finset ℕ)).sup fun G ↦ ∑ k ∈ G, ‖x k‖₊)
    rw [Finset.sup_singleton, coe_nnnorm_finset_sum]
  exact heq ▸ ENNReal.ofReal_le_ofReal hle

/-- Finite-subfamily seminorm `p_ℬ(x) = sup_{F ∈ ℬ} ∑_{k ∈ F} |x_k|` on `CombExh ℱ`. -/
noncomputable def combExhSeminorm (ℬ : CombFinSubfamily ℱ) : Seminorm ℝ (CombExh ℱ) :=
  (combFinSeminorm ℱ ℬ).comp (combExhToCombFinLI ℱ).toLinearMap

@[simp] theorem combExhSeminorm_apply (ℬ : CombFinSubfamily ℱ) (x : CombExh ℱ) :
    combExhSeminorm ℱ ℬ x = ((ℬ.1.sup fun F ↦ ∑ k ∈ F, ‖x k‖₊ : ℝ≥0) : ℝ) := by
  simp [combExhSeminorm]

theorem combExhSeminorm_le_norm (ℬ : CombFinSubfamily ℱ) (x : CombExh ℱ) :
    combExhSeminorm ℱ ℬ x ≤ ‖x‖ :=
  combFinSeminorm_le_norm ℱ ℬ (combExhToCombFinLI ℱ x)

/-- Condition (A1) for `combExhSeminorm ℱ`. -/
theorem norm_eq_iSup_combExhSeminorm (x : CombExh ℱ) :
    ‖x‖ = ⨆ ℬ : CombFinSubfamily ℱ, combExhSeminorm ℱ ℬ x := by
  simpa [combExhSeminorm] using norm_eq_iSup_combFinSeminorm ℱ (combExhToCombFinLI ℱ x)

private theorem l1_tsum_enorm_eq_ofReal (x : lp (fun _ : ℕ ↦ ℝ) 1) :
    (∑' n : ℕ, ‖x n‖ₑ) = ENNReal.ofReal ‖x‖ := by
  have hsum : Summable fun n : ℕ ↦ ‖x n‖ := by
    simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) x]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
  exact tsum_congr fun n ↦ (ofReal_norm (x n)).symm

private theorem l1_combNorm_le (x : lp (fun _ : ℕ ↦ ℝ) 1) : combNorm ℱ x ≤ 1 * ‖x‖ := by
  have hlt : combExtNorm ℱ x < ⊤ :=
    (combExtNorm_le_tsum ℱ x).trans_lt (l1_tsum_enorm_eq_ofReal x ▸ ENNReal.ofReal_lt_top)
  rw [one_mul, combNorm, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg x),
    ENNReal.ofReal_toReal hlt.ne]
  exact (combExtNorm_le_tsum ℱ x).trans_eq (l1_tsum_enorm_eq_ofReal x)

/-- Continuous linear injection `ℓ¹ →L[ℝ] CombFin ℱ`. -/
noncomputable def l1ToCombFinCLM : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] CombFin ℱ :=
  LinearMap.mkContinuous
    { toFun x := ⟨x, (combExtNorm_le_tsum ℱ x).trans_lt
        (l1_tsum_enorm_eq_ofReal x ▸ ENNReal.ofReal_lt_top)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1 (l1_combNorm_le ℱ)

@[simp] theorem l1ToCombFinCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    l1ToCombFinCLM ℱ x n = x n := by change (⟨x, _⟩ : CombFin ℱ) n = x n; rfl

theorem l1ToCombFinCLM_injective : Function.Injective (l1ToCombFinCLM ℱ) :=
  fun _ _ h ↦ Subtype.ext (funext fun n ↦ by simpa using DFunLike.congr_fun h n)

/-- Continuous linear injection `CombFin ℱ →L[ℝ] ℓ^∞`. -/
noncomputable def combFinToLInftyCLM : CombFin ℱ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ∞ :=
  LinearMap.mkContinuous
    { toFun x := ⟨(x : ℕ → ℝ), memℓp_infty ⟨‖x‖, Set.forall_mem_range.2 fun n ↦
        CombFin.coord_norm_le_norm x n⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1
    fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) (CombFin.coord_norm_le_norm x)

@[simp] theorem combFinToLInftyCLM_apply (x : CombFin ℱ) (n : ℕ) :
    combFinToLInftyCLM ℱ x n = x n := by
  change (⟨(x : ℕ → ℝ), _⟩ : lp (fun _ : ℕ ↦ ℝ) ∞) n = x n; rfl

theorem combFinToLInftyCLM_injective : Function.Injective (combFinToLInftyCLM ℱ) :=
  fun _ _ h ↦ CombFin.ext fun n ↦ by simpa using congrFun (congrArg Subtype.val h) n

private theorem tsum_indicator_Ici_le_tsum_add (f : ℕ → ℝ) (m : ℕ) :
    (∑' k : ℕ, ‖(Set.Ici m).indicator f k‖ₑ) ≤ ∑' k : ℕ, ‖f (k + m)‖ₑ := by
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_; classical
  have hsub : (Finset.range N).filter (m ≤ ·) ⊆
      (Finset.range N).map ⟨fun k ↦ k + m, add_left_injective m⟩ := fun i hi ↦ by
    obtain ⟨hiN, him⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_map.2 ⟨i - m, Finset.mem_range.2 (by rw [Finset.mem_range] at hiN; omega),
      by dsimp; omega⟩
  calc ∑ i ∈ Finset.range N, ‖(Set.Ici m).indicator f i‖ₑ
      = ∑ i ∈ (Finset.range N).filter (m ≤ ·), ‖f i‖ₑ := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : m ≤ i <;> simp [hi]
    _ ≤ ∑ k ∈ Finset.range N, ‖f (k + m)‖ₑ :=
        (Finset.sum_le_sum_of_subset hsub).trans_eq (Finset.sum_map _ _ _)
    _ ≤ ∑' k : ℕ, ‖f (k + m)‖ₑ := sum_le_tsum (Finset.range N)

/-- Continuous linear injection `ℓ¹ →L[ℝ] CombExh ℱ`. -/
noncomputable def l1ToCombExhCLM : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] CombExh ℱ :=
  LinearMap.mkContinuous
    { toFun x := ⟨x, by
        have hsum : Summable fun n : ℕ ↦ ‖x n‖ := by
          simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).1 x.2
        have hc : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∑' k : ℕ, ‖x (k + (n + 1))‖))
            atTop (𝓝 0) := by
          have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp
            ((tendsto_sum_nat_add (fun k ↦ ‖x k‖)).comp (tendsto_add_atTop_nat 1))
          rwa [ENNReal.ofReal_zero] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
          (fun _ ↦ zero_le) fun n ↦ ?_
        refine ((combExtNorm_le_tsum ℱ _).trans
          (tsum_indicator_Ici_le_tsum_add (x : ℕ → ℝ) (n + 1))).trans_eq ?_
        change (∑' k : ℕ, ‖(x : ℕ → ℝ) (k + (n + 1))‖ₑ) =
          ENNReal.ofReal (∑' k : ℕ, ‖x (k + (n + 1))‖)
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
          (hsum.comp_injective (add_left_injective (n + 1)))]
        exact tsum_congr fun k ↦ (ofReal_norm (x (k + (n + 1)))).symm⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } 1 (l1_combNorm_le ℱ)

@[simp] theorem l1ToCombExhCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 1) (n : ℕ) :
    l1ToCombExhCLM ℱ x n = x n := by change (⟨x, _⟩ : CombExh ℱ) n = x n; rfl

theorem l1ToCombExhCLM_injective : Function.Injective (l1ToCombExhCLM ℱ) :=
  fun _ _ h ↦ Subtype.ext (funext fun n ↦ by simpa using DFunLike.congr_fun h n)

private theorem combExh_tendsto_cofinite (x : CombExh ℱ) :
    Tendsto (x : ℕ → ℝ) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]; refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    ((memCombExh_iff_tendsto_combNorm ℱ x).1 x.memCombExh').2 ε hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  have hle1 : ‖x n‖ₑ ≤ combExtNorm ℱ ((Set.Ici (N + 1)).indicator x) := by
    have h1 := enorm_apply_le_combExtNorm ℱ ((Set.Ici (N + 1)).indicator x) n
    rwa [Set.indicator_of_mem hn] at h1
  have hnt : combExtNorm ℱ ((Set.Ici (N + 1)).indicator x) ≠ ⊤ :=
    ((combExtNorm_indicator_le ℱ _ x).trans_lt x.memCombExh'.memCombFin).ne
  have hle2 : ‖x n‖ ≤ combNorm ℱ ((Set.Ici (N + 1)).indicator x) := by
    rw [← toReal_eNorm, combNorm]; exact ENNReal.toReal_mono hnt hle1
  have h3 := hN N le_rfl
  rw [dist_zero_right, combNorm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← combNorm] at h3
  exact hle2.trans_lt h3

/-- Continuous linear injection `CombExh ℱ →L[ℝ] C₀(ℕ, ℝ)`. -/
noncomputable def combExhToC0CLM : CombExh ℱ →L[ℝ] C₀(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun x := ZeroAtInftyContinuousMap.mkOfDiscrete x (combExh_tendsto_cofinite ℱ x)
      map_add' x y := by ext n; simp
      map_smul' c x := by ext n; simp } 1
    fun x ↦ by
      rw [one_mul]; refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg x)).2 fun n ↦ ?_
      change ‖ZeroAtInftyContinuousMap.mkOfDiscrete x (combExh_tendsto_cofinite ℱ x) n‖ ≤ ‖x‖
      rw [ZeroAtInftyContinuousMap.coe_mkOfDiscrete]; exact CombExh.coord_norm_le_norm x n

@[simp] theorem combExhToC0CLM_apply (x : CombExh ℱ) (n : ℕ) :
    combExhToC0CLM ℱ x n = x n := by
  change ZeroAtInftyContinuousMap.mkOfDiscrete x (combExh_tendsto_cofinite ℱ x) n = x n; simp

theorem combExhToC0CLM_injective : Function.Injective (combExhToC0CLM ℱ) :=
  fun _ _ h ↦ CombExh.ext fun n ↦ by simpa using DFunLike.congr_fun h n

end CombOpsAndEmbeddings


end Papers.arxiv_2610_09810
