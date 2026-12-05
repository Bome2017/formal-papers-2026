module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Amit, "Explicit upper bounds on the
   threshold of one-dimensional long-range percolation", arXiv:2610.11872,
   https://arxiv.org/abs/2610.11872. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11872.Model
public import Papers.arxiv_2610_11872.SibuyaSteps
public import Papers.arxiv_2610_11872.ExplicitBounds
public import Papers.arxiv_2610_11872.BlockRenormalization

import PaperLib.Analysis.Calculus.RadialPotential
import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Block Renormalization Ingredients and Explicit Strict Sub-Unity Threshold Bound

Quantitative block-renormalization bounds for block-goodness probability $g_L$, inter-block
distance weight sum $D_r$, and inter-block link cost $(p^{(L)}_r)^{-1} - 1$, yielding the explicit
strict upper bound $C_c(\sigma) < 1$ for all $0 < \sigma < 1$ via Sibuya coarse-grained block
paths (`\label{lem:ingredients}`, §2.4 lines 442--448, §5 lines 838--886 of
`lr_upper_bound_arxiv.tex`).

Main declarations: `blockMeanDeg`, `blockMeanDeg_pos`, `blockMeanDeg_mul_eq`,
`integral_interBlockOpenCount_eq`, `goodBlockProb_ge_prod`, `blockMeanDeg_ge`,
`one_sub_blockLinkProb_le_exp`, `inv_blockLinkProb_sub_one_le_exp`, `inv_exp_sub_one_le_inv`,
`inv_mul_blockMeanDeg_le`, `inv_blockLinkProb_sub_one_le`, `exists_blockSize_ge`,
`smallestBlockSize`, `smallestBlockSize_spec`, `critC_le_one_sub_of_blockSize`,
`critC_le_smallestBlockSize`, `critC_lt_one`, `block_coarse_graining_nonvacuous_witness`.

Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2610_11872

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Papers.arxiv_2610_11872

/-! ### Private measurability and algebraic helpers -/

private lemma measurableSet_blockSigma_of_factors {S : Set LRBond} (hS : S.Finite)
    {A : Set (LRBond → Bool)}
    (hfac : ∀ ω₁ ω₂, (∀ b ∈ S, ω₁ b = ω₂ b) → (ω₁ ∈ A ↔ ω₂ ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun b ω ↦ ω b) S] A := by
  classical
  have : Finite S := hS.to_subtype
  let Z : LRBond → (LRBond → Bool) → Bool := fun b ω ↦ ω b
  let f : (LRBond → Bool) → Bool := fun ω ↦ decide (ω ∈ A)
  let g : (S → Bool) → Bool := fun η ↦ f (fun b ↦ if hb : b ∈ S then η ⟨b, hb⟩ else false)
  have hf_eq : f = g ∘ S.domRestrict := funext fun ω ↦ by
    simp only [f, g, Function.comp_apply, decide_eq_decide]
    exact hfac ω (fun b ↦ if hb : b ∈ S then S.domRestrict ω ⟨b, hb⟩ else false)
      fun _ hb ↦ by simp [hb]
  have hf_meas : Measurable[TauCeti.Probability.blockSigma Z S] f :=
    hf_eq ▸ Measurable.comp
      (fun _ _ ↦ by rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]; trivial)
      (Measurable.of_comap_le (TauCeti.Probability.blockSigma_eq_comap_restrict Z S).ge)
  convert (measurableSet_singleton true).preimage hf_meas using 1; ext ω; simp [f]

private lemma fin_prod_lt_one_aux {L : ℕ} {f : Fin L → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) {x₀ : Fin L} (hlt : f x₀ < 1) : ∏ x : Fin L, f x < 1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ x₀)]
  exact (mul_le_mul_of_nonneg_left
    (Finset.prod_le_one₀ (fun x _ ↦ h0 x) fun x _ ↦ h1 x) (h0 x₀)).trans_lt (by linarith)

private lemma blockLinkProb_pos_of_nonneg {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) (r : ℕ+) : 0 < blockLinkProb σ C L r := by
  let d : Fin L → Fin L → ℕ+ := fun x y ↦ ⟨(r : ℕ) * L + y.1 - x.1, blockPairDist_pos L r x y⟩
  rw [blockLinkProb_def]; change 0 < 1 - ∏ x : Fin L, ∏ y : Fin L, (1 - lrProb σ C (d x y))
  rw [sub_pos]
  have hf0 : ∀ x y, 0 ≤ 1 - lrProb σ C (d x y) :=
    fun _ _ ↦ sub_nonneg.mpr (lrProb_le_one hσ hC0.le hC1 _)
  have hf1 : ∀ x y, 1 - lrProb σ C (d x y) ≤ 1 :=
    fun _ _ ↦ sub_le_self 1 (lrProb_nonneg hC0.le _)
  have hpos0 : 0 < lrProb σ C (d ⟨0, hL⟩ ⟨0, hL⟩) := by
    rw [lrProb_def]; exact div_pos hC0 (Real.rpow_pos_of_pos (by exact_mod_cast (d _ _).pos) _)
  exact fin_prod_lt_one_aux (fun x ↦ Finset.prod_nonneg fun y _ ↦ hf0 x y)
    (fun x ↦ Finset.prod_le_one₀ (fun y _ ↦ hf0 x y) fun y _ ↦ hf1 x y)
    (fin_prod_lt_one_aux (hf0 ⟨0, hL⟩) (hf1 ⟨0, hL⟩) (sub_lt_self 1 hpos0))

private lemma one_sub_pow_le_mul {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (n : ℕ) :
    1 - C ^ n ≤ (n : ℝ) * (1 - C) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have hmul := mul_le_mul hC1 ih (sub_nonneg.mpr (pow_le_one₀ hC0 hC1)) zero_le_one
    linarith [show 1 - C ^ (n + 1) = (1 - C) + C * (1 - C ^ n) by ring]

private lemma riemannZeta_re_pos_of_gt_one {s : ℝ} (hs : 1 < s) :
    0 < (riemannZeta (s : ℂ)).re := by
  have h := riemannZeta_one_add_re_pos (sub_pos.mpr hs)
  rwa [show (1 + ((s - 1 : ℝ) : ℂ)) = (s : ℂ) by push_cast; ring] at h

/-! ### Section 1: Inter-block distance weight sum $D_r$ and mean open-bond count -/

/-- Inter-block distance weight sum
$D_r = \sum_{x \in B_0,\, y \in B_r} (y - x)^{-(1 + \sigma)}$ for blocks of size $L$ at distance
$r \ge 1$. -/
noncomputable def blockMeanDeg (σ : ℝ) (L : ℕ) (r : ℕ+) : ℝ :=
  ∑ x ∈ Finset.range L, ∑ y ∈ Finset.range L,
    ((((r : ℕ) * L : ℤ) + (y : ℤ) - (x : ℤ) : ℤ) : ℝ) ^ (-(1 + σ))

/-- Definitional expansion of `blockMeanDeg`. -/
theorem blockMeanDeg_def (σ : ℝ) (L : ℕ) (r : ℕ+) :
    blockMeanDeg σ L r = ∑ x ∈ Finset.range L, ∑ y ∈ Finset.range L,
      ((((r : ℕ) * L : ℤ) + (y : ℤ) - (x : ℤ) : ℤ) : ℝ) ^ (-(1 + σ)) := by rfl

/-- For blocks of size $L = 1$, `blockMeanDeg σ 1 r` equals $r^{-(1 + \sigma)}$. -/
@[simp]
theorem blockMeanDeg_one (σ : ℝ) (r : ℕ+) : blockMeanDeg σ 1 r = (r : ℝ) ^ (-(1 + σ)) := by
  rw [blockMeanDeg_def, Finset.sum_range_one, Finset.sum_range_one]; simp

private lemma blockPairIntDist_pos {L : ℕ} (r : ℕ+) {x y : ℕ} (hx : x < L) :
    (0 : ℝ) < ((((r : ℕ) * L : ℤ) + (y : ℤ) - (x : ℤ) : ℤ) : ℝ) := by
  have hrL : L ≤ (r : ℕ) * L := Nat.le_mul_of_pos_left L r.pos
  exact_mod_cast (by omega : (0 : ℤ) < ((r : ℕ) * L : ℤ) + (y : ℤ) - (x : ℤ))

/-- Strict positivity of `blockMeanDeg σ L r` for every block size $L \ge 1$. -/
theorem blockMeanDeg_pos {σ : ℝ} {L : ℕ} (hL : 1 ≤ L) (r : ℕ+) : 0 < blockMeanDeg σ L r := by
  rw [blockMeanDeg_def]
  have hne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr hL⟩
  exact Finset.sum_pos (fun x hx ↦ Finset.sum_pos (fun y _ ↦
    Real.rpow_pos_of_pos (blockPairIntDist_pos r (Finset.mem_range.mp hx)) _) hne) hne

/-- Nonnegativity of `blockMeanDeg σ L r` for every $L \in \mathbb{N}$. -/
theorem blockMeanDeg_nonneg (σ : ℝ) (L : ℕ) (r : ℕ+) : 0 ≤ blockMeanDeg σ L r := by
  rw [blockMeanDeg_def]
  exact Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y _ ↦
    (Real.rpow_pos_of_pos (blockPairIntDist_pos r (Finset.mem_range.mp hx)) _).le

/-- Scaling identity $C D_r = \sum_{x \in B_0,\, y \in B_r} p_{y - x}$ expressing $C D_r$ as the
total open-bond probability sum between $B_0$ and $B_r$. -/
theorem blockMeanDeg_mul_eq (σ C : ℝ) (L : ℕ) (r : ℕ+) :
    C * blockMeanDeg σ L r =
      ∑ x : Fin L, ∑ y : Fin L,
        lrProb σ C ⟨(r : ℕ) * L + y.1 - x.1, blockPairDist_pos L r x y⟩ := by
  rw [blockMeanDeg_def,
    ← Fin.sum_univ_eq_sum_range (fun x ↦ ∑ y ∈ Finset.range L,
      ((((r : ℕ) * L : ℤ) + (y : ℤ) - (x : ℤ) : ℤ) : ℝ) ^ (-(1 + σ))) L, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range
    (fun y ↦ ((((r : ℕ) * L : ℤ) + (y : ℤ) - (x.1 : ℤ) : ℤ) : ℝ) ^ (-(1 + σ))) L, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  let d : ℕ+ := ⟨(r : ℕ) * L + y.1 - x.1, blockPairDist_pos L r x y⟩
  have hd_eq : ((((r : ℕ) * L : ℤ) + (y.1 : ℤ) - (x.1 : ℤ) : ℤ) : ℝ) = (d : ℝ) := by
    have := Nat.le_mul_of_pos_left L r.pos; have := x.isLt
    exact_mod_cast (by dsimp [d]; omega :
      (((r : ℕ) * L : ℤ) + (y.1 : ℤ) - (x.1 : ℤ) : ℤ) = ((d : ℕ) : ℤ))
  change C * _ = lrProb σ C d
  rw [hd_eq, lrProb_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (d : ℝ))]

private lemma integrable_and_integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert has]
    exact ⟨ha_int.add hs_int,
      (integral_add ha_int hs_int).trans (congrArg (∫ ω, f a ω ∂μ + ·) hs_eq)⟩

/-- Under `lrMeasure σ C` ($\sigma \ge 0$, $0 \le C \le 1$), $C D_r$ equals the expected number of
open bonds joining $B_0$ and $B_r$. -/
theorem integral_interBlockOpenCount_eq {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (L : ℕ) (r : ℕ+) :
    (∫ ω, (∑ x : Fin L, ∑ y : Fin L,
        {η : LRBond → Bool |
          bondOpen η (x.1 : ℤ) ((r : ℕ) * (L : ℤ) + (y.1 : ℤ))}.indicator
            (fun _ ↦ (1 : ℝ)) ω) ∂lrMeasure σ C) = C * blockMeanDeg σ L r := by
  have hint_ind : ∀ (x y : Fin L),
      Integrable ({η : LRBond → Bool |
        bondOpen η (x.1 : ℤ) ((r : ℕ) * (L : ℤ) + (y.1 : ℤ))}.indicator (fun _ ↦ (1 : ℝ)))
        (lrMeasure σ C) :=
    fun _ _ ↦ (integrable_const (1 : ℝ)).indicator (measurableSet_bondOpen _ _)
  rw [(integrable_and_integral_finset_sum_aux Finset.univ fun x _ ↦
      (integrable_and_integral_finset_sum_aux Finset.univ fun y _ ↦ hint_ind x y).1).2,
    blockMeanDeg_mul_eq]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [(integrable_and_integral_finset_sum_aux Finset.univ fun y _ ↦ hint_ind x y).2]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hlt : (x.1 : ℤ) < (r : ℕ) * (L : ℤ) + (y.1 : ℤ) := by
    have := Nat.le_mul_of_pos_left L r.pos; have := x.isLt; omega
  rw [integral_indicator_const _ (measurableSet_bondOpen _ _), smul_eq_mul, mul_one]
  exact lrMeasure_bondOpen hσ hC0 hC1 (by
    have := Nat.le_mul_of_pos_left L r.pos; have := x.isLt
    rw [PNat.mk_coe, abs_of_pos (sub_pos.mpr hlt)]; omega)

/-! ### Section 2: Left-attachment lower bound on $g_L$ -/

private lemma leftAttach_subset_isGoodBlock {L : ℕ} (hL : 1 ≤ L) :
    (⋂ t : Finset.Ico 1 L,
        {ω : LRBond → Bool | ∃ s : Fin t.1, bondOpen ω (s.1 : ℤ) (t.1 : ℤ)}) ⊆
      {ω : LRBond → Bool | isGoodBlock ω L 0} := fun ω hω ↦ by
  have hmem0 : ∀ k : ℕ, k < L → (k : ℤ) ∈ blockSites L 0 := fun k hk ↦ by
    rw [mem_blockSites]; simp only [zero_mul, zero_add, one_mul]
    exact ⟨by omega, by exact_mod_cast hk⟩
  have hreach : ∀ m : ℕ, (hm : m < L) →
      ((lrOpenGraph ω).induce (blockSites L 0)).Reachable ⟨0, hmem0 0 hL⟩ ⟨m, hmem0 m hm⟩ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exact SimpleGraph.Reachable.refl _
      · obtain ⟨s, hs_open⟩ := Set.mem_iInter.mp hω ⟨m, Finset.mem_Ico.mpr ⟨hm_pos, hm⟩⟩
        exact (ih s.1 s.isLt (s.isLt.trans hm)).trans (SimpleGraph.Adj.reachable hs_open)
  rw [Set.mem_ofPred_eq, isGoodBlock_def, SimpleGraph.connected_iff]
  refine ⟨fun u v ↦ ?_, ⟨⟨0, hmem0 0 hL⟩⟩⟩
  have hu := (mem_blockSites L 0 u.1).mp u.2; have hv := (mem_blockSites L 0 v.1).mp v.2
  have hu0 : 0 ≤ u.1 := by linarith
  have hv0 : 0 ≤ v.1 := by linarith
  have huL : u.1.toNat < L := (Int.toNat_lt hu0).mpr (by linarith)
  have hvL : v.1.toNat < L := (Int.toNat_lt hv0).mpr (by linarith)
  have hu_eq : (⟨(u.1.toNat : ℤ), hmem0 u.1.toNat huL⟩ : blockSites L 0) = u :=
    Subtype.ext (Int.toNat_of_nonneg hu0)
  have hv_eq : (⟨(v.1.toNat : ℤ), hmem0 v.1.toNat hvL⟩ : blockSites L 0) = v :=
    Subtype.ext (Int.toNat_of_nonneg hv0)
  exact (hu_eq ▸ hreach u.1.toNat huL).symm.trans (hv_eq ▸ hreach v.1.toNat hvL)

private lemma lrMeasure_leftAttach_eq {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (t : ℕ) :
    (lrMeasure σ C).real {ω : LRBond → Bool | ∃ s : Fin t, bondOpen ω (s.1 : ℤ) (t : ℤ)} =
      1 - ∏ j ∈ Finset.range t, (1 - lrProb σ C ⟨j + 1, Nat.succ_pos j⟩) := by
  classical
  let E : Set (LRBond → Bool) := {ω | ∃ s : Fin t, bondOpen ω (s.1 : ℤ) (t : ℤ)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ s : Fin t, {ω : LRBond → Bool | bondOpen ω (s.1 : ℤ) (t : ℤ)} by
      ext ω; simp [E]]
    exact MeasurableSet.iUnion fun _ ↦ measurableSet_bondOpen _ _
  have hb_lt : ∀ j : Fin t, ((t - 1 - j.1 : ℕ) : ℤ) < (t : ℤ) := fun j ↦ by
    have := j.isLt; omega
  let b : Fin t → LRBond := fun j ↦ ⟨(((t - 1 - j.1 : ℕ) : ℤ), (t : ℤ)), hb_lt j⟩
  have hb_inj : Function.Injective b := fun j₁ j₂ h ↦ by
    have h1 := congrArg (fun e : LRBond ↦ e.1.1) h; dsimp only [b] at h1
    have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega)
  have hlen : ∀ j : Fin t, lrBondLen (b j) = ⟨j.1 + 1, Nat.succ_pos j.1⟩ := fun j ↦
    PNat.eq (by
      rw [← Int.natCast_inj, lrBondLen_coe, PNat.mk_coe]; dsimp [b]; have := j.isLt; omega)
  have hcompl : Eᶜ =
      ⋂ e ∈ Finset.univ.image b, (fun ω : LRBond → Bool ↦ ω e) ⁻¹' ({false} : Set Bool) := by
    ext ω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, Set.mem_iInter,
      Finset.mem_image, Finset.mem_univ, true_and, Set.mem_preimage, Set.mem_singleton_iff,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine ⟨fun h j ↦ Bool.eq_false_iff.mpr ((bondOpen_of_lt (hb_lt j)).not.mp
        (h ⟨t - 1 - j.1, by omega⟩)), fun h s hs ↦ ?_⟩
    let j : Fin t := ⟨t - 1 - s.1, by have := s.isLt; omega⟩
    have hs_eq : t - 1 - j.1 = s.1 := by dsimp only [j]; have := s.isLt; omega
    have hs_lt : (s.1 : ℤ) < (t : ℤ) := by exact_mod_cast s.isLt
    rw [bondOpen_of_lt hs_lt] at hs
    have hbj : b j = ⟨((s.1 : ℤ), (t : ℤ)), hs_lt⟩ :=
      Subtype.ext (Prod.ext (by simp [b, hs_eq]) rfl)
    have hbf : ω (b j) = false := h j
    rw [hbj] at hbf; change ω ⟨((s.1 : ℤ), (t : ℤ)), hs_lt⟩ = true at hs
    rw [hs] at hbf; cases hbf
  have hmeas_compl : lrMeasure σ C Eᶜ =
      ∏ j : Fin t, ENNReal.ofReal (1 - lrProb σ C (lrBondLen (b j))) := by
    rw [hcompl, lrMeasure_def, (iIndepFun_eval_bernoulliProdMeasure
      (fun e ↦ lrUnitProb σ C (lrBondLen e))).measure_inter_preimage_eq_mul (Finset.univ.image b)
      (sets := fun _ ↦ ({false} : Set Bool)) (fun _ _ ↦ measurableSet_singleton false),
      Finset.prod_image (fun _ _ _ _ h ↦ hb_inj h)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change bernoulliProdMeasure (fun e ↦ lrUnitProb σ C (lrBondLen e)) {ω | ω (b j) = false} = _
    rw [bernoulliProdMeasure_eval_false, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, lrUnitProb_coe hσ hC0 hC1]
  have hreal_compl : (lrMeasure σ C).real Eᶜ =
      ∏ j ∈ Finset.range t, (1 - lrProb σ C ⟨j + 1, Nat.succ_pos j⟩) := by
    rw [measureReal_def, hmeas_compl, ENNReal.toReal_prod,
      ← Fin.prod_univ_eq_prod_range (fun j ↦ 1 - lrProb σ C ⟨j + 1, Nat.succ_pos j⟩) t]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (lrProb_le_one hσ hC0 hC1 _)), hlen j]
  rw [measureReal_compl hE_meas,
    show (lrMeasure σ C).real Set.univ = 1 from by simp [measureReal_def]] at *
  linarith [hreal_compl]

/-- Left-attachment product lower bound
$g_L \ge \prod_{t = 1}^{L - 1} \bigl(1 - \prod_{j = 1}^t (1 - p_j)\bigr)$ for $\sigma \ge 0$,
$0 \le C \le 1$, and $L \ge 1$. -/
theorem goodBlockProb_ge_prod {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) :
    ∏ t ∈ Finset.Ico 1 L,
        (1 - ∏ j ∈ Finset.range t, (1 - lrProb σ C ⟨j + 1, Nat.succ_pos j⟩)) ≤
      goodBlockProb σ C L := by
  let ι := Finset.Ico 1 L
  let B : ι → Set LRBond := fun t ↦ {e : LRBond | 0 ≤ e.1.1 ∧ e.1.2 = (t.1 : ℤ)}
  let A : ι → Set (LRBond → Bool) :=
    fun t ↦ {ω | ∃ s : Fin t.1, bondOpen ω (s.1 : ℤ) (t.1 : ℤ)}
  have hB_disj : Pairwise fun t₁ t₂ : ι ↦ Disjoint (B t₁) (B t₂) := fun t₁ t₂ hne ↦
    Set.disjoint_left.mpr fun e h₁ h₂ ↦ hne (Subtype.ext (Int.ofNat.inj (h₁.2.symm.trans h₂.2)))
  have hB_fin : ∀ t : ι, (B t).Finite := fun t ↦
    (((Set.finite_Ico (0 : ℤ) (t.1 : ℤ)).prod
      (Set.finite_singleton (t.1 : ℤ))).preimage Subtype.val_injective.injOn).subset
      fun e he ↦ ⟨⟨he.1, he.2 ▸ e.2⟩, he.2⟩
  have hA_meas : ∀ t : ι,
      MeasurableSet[TauCeti.Probability.blockSigma (fun e ω ↦ ω e) (B t)] (A t) := fun t ↦
    measurableSet_blockSigma_of_factors (hB_fin t) fun ω₁ ω₂ hω ↦ exists_congr fun s ↦ by
      have hslt : (s.1 : ℤ) < (t.1 : ℤ) := by exact_mod_cast s.isLt
      rw [bondOpen_of_lt hslt, bondOpen_of_lt hslt,
        hω ⟨((s.1 : ℤ), (t.1 : ℤ)), hslt⟩ ⟨Int.natCast_nonneg s.1, rfl⟩]
  have hindep : iIndepSet A (lrMeasure σ C) :=
    PaperLib.ProbabilityTheory.iIndepSet_of_measurableSet_blockSigma
      (lrMeasure_def σ C ▸ iIndepFun_eval_bernoulliProdMeasure _)
      (fun e ↦ measurable_pi_apply e) hB_disj hA_meas
  have hmeas_inter : lrMeasure σ C (⋂ t : ι, A t) = ∏ t : ι, lrMeasure σ C (A t) := by
    simpa using hindep.meas_biInter (Finset.univ : Finset ι)
  have hreal_inter : (lrMeasure σ C).real (⋂ t : ι, A t) =
      ∏ t ∈ Finset.Ico 1 L,
        (1 - ∏ j ∈ Finset.range t, (1 - lrProb σ C ⟨j + 1, Nat.succ_pos j⟩)) := by
    rw [measureReal_def, hmeas_inter, ENNReal.toReal_prod,
      ← Finset.prod_coe_sort (Finset.Ico 1 L)]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [← measureReal_def]
    exact lrMeasure_leftAttach_eq hσ hC0 hC1 t.1
  rw [← hreal_inter, goodBlockProb_def]
  exact measureReal_mono (leftAttach_subset_isGoodBlock hL)

/-! ### Section 3: Convexity lower bound on $D_r$ -/

/-- Jensen lower bound $D_r \ge L^{1 - \sigma} r^{-(1 + \sigma)}$ for $\sigma \ge 0$, $L \ge 1$,
and $r \in \mathbb{N}^+$. -/
theorem blockMeanDeg_ge {σ : ℝ} (hσ : 0 ≤ σ) {L : ℕ} (hL : 1 ≤ L) (r : ℕ+) :
    (L : ℝ) ^ (1 - σ) * (r : ℝ) ^ (-(1 + σ)) ≤ blockMeanDeg σ L r := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast r.pos
  have hLsq_pos : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos hL_pos
  let S : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.range L
  let w : ℕ × ℕ → ℝ := fun _ ↦ ((L : ℝ) ^ 2)⁻¹
  let f : ℕ × ℕ → ℝ := fun p ↦ ((((r : ℕ) * L : ℤ) + (p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ)
  have hw_nn : ∀ p ∈ S, 0 ≤ w p := fun _ _ ↦ by positivity
  have hw_sum : ∑ p ∈ S, w p = 1 := by
    simp only [S, w, Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
    push_cast; rw [← sq]; exact mul_inv_cancel₀ hLsq_pos.ne'
  have hf_mem : ∀ p ∈ S, f p ∈ Set.Ioi (0 : ℝ) := fun p hp ↦
    blockPairIntDist_pos r (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
  have havg : ∑ p ∈ S, w p • f p = (r : ℝ) * (L : ℝ) := by
    simp only [S, w, f, smul_eq_mul, ← Finset.mul_sum, Finset.sum_product]
    have hsum_eq : ∑ x ∈ Finset.range L, ∑ y ∈ Finset.range L,
        ((((r : ℕ) * L : ℤ) + (y : ℤ) - (x : ℤ) : ℤ) : ℝ) =
        (L : ℝ) ^ 2 * ((r : ℝ) * (L : ℝ)) := by
      have hcast : ∀ x y : ℕ,
          ((((r : ℕ) * L : ℤ) + (y : ℤ) - (x : ℤ) : ℤ) : ℝ) =
            (r : ℝ) * (L : ℝ) + (y : ℝ) - (x : ℝ) := fun _ _ ↦ by push_cast; ring
      simp_rw [hcast, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [hsum_eq, inv_mul_cancel_left₀ hLsq_pos.ne']
  have hjensen := (convexOn_rpow_neg (q := 1 + σ) (by linarith)).map_sum_le hw_nn hw_sum hf_mem
  rw [havg, show ∑ p ∈ S, w p • f p ^ (-(1 + σ)) = ((L : ℝ) ^ 2)⁻¹ * blockMeanDeg σ L r from by
    simp only [S, w, f, blockMeanDeg_def, smul_eq_mul, ← Finset.mul_sum, Finset.sum_product]]
    at hjensen
  have hmul := (mul_le_mul_of_nonneg_left hjensen hLsq_pos.le).trans_eq
    (mul_inv_cancel_left₀ hLsq_pos.ne' _)
  have hlhs : (L : ℝ) ^ 2 * ((r : ℝ) * (L : ℝ)) ^ (-(1 + σ)) =
      (L : ℝ) ^ (1 - σ) * (r : ℝ) ^ (-(1 + σ)) := by
    rw [Real.mul_rpow hr_pos.le hL_pos.le,
      show (L : ℝ) ^ 2 * ((r : ℝ) ^ (-(1 + σ)) * (L : ℝ) ^ (-(1 + σ))) =
        ((L : ℝ) ^ (2 : ℕ) * (L : ℝ) ^ (-(1 + σ))) * (r : ℝ) ^ (-(1 + σ)) by ring,
      ← Real.rpow_natCast (L : ℝ) 2, ← Real.rpow_add hL_pos,
      show ((2 : ℕ) : ℝ) + -(1 + σ) = 1 - σ by push_cast; ring]
  exact hlhs ▸ hmul

/-! ### Section 4: Exponential and power-law upper bounds on $1 / p^{(L)}_r - 1$ -/

/-- Complementary inter-block link probability upper bound
$1 - p^{(L)}_r \le e^{-C D_r}$ for $\sigma \ge 0$ and $0 \le C \le 1$. -/
theorem one_sub_blockLinkProb_le_exp {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1)
    (L : ℕ) (r : ℕ+) :
    1 - blockLinkProb σ C L r ≤ Real.exp (-(C * blockMeanDeg σ L r)) := by
  let d : Fin L → Fin L → ℕ+ := fun x y ↦ ⟨(r : ℕ) * L + y.1 - x.1, blockPairDist_pos L r x y⟩
  rw [blockLinkProb_def, sub_sub_cancel, blockMeanDeg_mul_eq, ← Finset.sum_neg_distrib]
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀
    (fun x _ ↦ Finset.prod_nonneg fun y _ ↦ sub_nonneg.mpr (lrProb_le_one hσ hC0 hC1 (d x y)))
    fun x _ ↦ Finset.prod_le_prod₀
      (fun y _ ↦ sub_nonneg.mpr (lrProb_le_one hσ hC0 hC1 (d x y)))
      fun y _ ↦ by linarith [Real.add_one_le_exp (-lrProb σ C (d x y))]

/-- Exponential upper bound $(p^{(L)}_r)^{-1} - 1 \le (e^{C D_r} - 1)^{-1}$ for $\sigma \ge 0$,
$0 < C \le 1$, and $L \ge 1$. -/
theorem inv_blockLinkProb_sub_one_le_exp {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) (r : ℕ+) :
    1 / blockLinkProb σ C L r - 1 ≤ 1 / (Real.exp (C * blockMeanDeg σ L r) - 1) := by
  let p := blockLinkProb σ C L r
  let a := C * blockMeanDeg σ L r
  have hp_pos : 0 < p := blockLinkProb_pos_of_nonneg hσ hC0 hC1 hL r
  have ha_pos : 0 < a := mul_pos hC0 (blockMeanDeg_pos hL r)
  have hq : 1 - p ≤ Real.exp (-a) := one_sub_blockLinkProb_le_exp hσ hC0.le hC1 L r
  have h1m_pos : 0 < 1 - Real.exp (-a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos))
  have hstep1 : 1 / p - 1 = (1 - p) / p := by field_simp [hp_pos.ne']
  have hstep2 : (1 - p) / p ≤ Real.exp (-a) / (1 - Real.exp (-a)) :=
    (div_le_div_of_nonneg_right hq hp_pos.le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos (-a)).le h1m_pos (by linarith))
  have hstep3 : Real.exp (-a) / (1 - Real.exp (-a)) = 1 / (Real.exp a - 1) := by
    have hexp_sub : Real.exp a - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha_pos)).ne'
    rw [div_eq_div_iff h1m_pos.ne' hexp_sub, mul_sub, mul_one, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]
  exact hstep1 ▸ hstep3 ▸ hstep2

/-- Elementary convexity bound $(e^a - 1)^{-1} \le a^{-1}$ for $a > 0$. -/
theorem inv_exp_sub_one_le_inv {a : ℝ} (ha : 0 < a) :
    1 / (Real.exp a - 1) ≤ 1 / a := by
  have h := div_le_div_of_nonneg_right (TauCeti.div_exp_sub_one_le_one ha.le) ha.le
  rwa [div_right_comm, div_self ha.ne'] at h

/-- Reciprocal inter-block mean degree bound
$(C D_r)^{-1} \le r^{1 + \sigma} / (C L^{1 - \sigma})$ for $\sigma \ge 0$, $C > 0$, and $L \ge 1$.
-/
theorem inv_mul_blockMeanDeg_le {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 < C) {L : ℕ} (hL : 1 ≤ L)
    (r : ℕ+) :
    1 / (C * blockMeanDeg σ L r) ≤ (r : ℝ) ^ (1 + σ) / (C * (L : ℝ) ^ (1 - σ)) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast r.pos
  have hlow_pos : 0 < C * ((L : ℝ) ^ (1 - σ) * (r : ℝ) ^ (-(1 + σ))) :=
    mul_pos hC0 (mul_pos (Real.rpow_pos_of_pos hL_pos _) (Real.rpow_pos_of_pos hr_pos _))
  refine (one_div_le_one_div_of_le hlow_pos
    (mul_le_mul_of_nonneg_left (blockMeanDeg_ge hσ hL r) hC0.le)).trans_eq ?_
  rw [Real.rpow_neg hr_pos.le]
  have hCL_ne : C * (L : ℝ) ^ (1 - σ) ≠ 0 :=
    (mul_pos hC0 (Real.rpow_pos_of_pos hL_pos _)).ne'
  have hrp_ne : (r : ℝ) ^ (1 + σ) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  field_simp [hCL_ne, hrp_ne]

/-- Combined inter-block shared-link cost upper bound
$(p^{(L)}_r)^{-1} - 1 \le r^{1 + \sigma} / (C L^{1 - \sigma})$ for $\sigma \ge 0$, $0 < C \le 1$,
and $L \ge 1$. -/
theorem inv_blockLinkProb_sub_one_le {σ C : ℝ} (hσ : 0 ≤ σ) (hC0 : 0 < C) (hC1 : C ≤ 1)
    {L : ℕ} (hL : 1 ≤ L) (r : ℕ+) :
    1 / blockLinkProb σ C L r - 1 ≤ (r : ℝ) ^ (1 + σ) / (C * (L : ℝ) ^ (1 - σ)) :=
  (inv_blockLinkProb_sub_one_le_exp hσ hC0 hC1 hL r).trans
    ((inv_exp_sub_one_le_inv (mul_pos hC0 (blockMeanDeg_pos hL r))).trans
      (inv_mul_blockMeanDeg_le hσ hC0 hL r))

/-! ### Section 5: Explicit strict sub-unity threshold bound $C_c(\sigma) < 1$ -/

/-- Existence of a block size $L \ge 2$ satisfying
$4 W(\pi_\alpha) \alpha^2 \zeta(1 + 2\alpha - \sigma) \le L^{1 - \sigma}$ for $0 < \sigma < 1$ and
$\sigma / 2 < \alpha < 1 / 2$. -/
theorem exists_blockSize_ge {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) :
    ∃ L : ℕ, 2 ≤ L ∧ 4 * overlapSum (sibuyaStep α) *
      (α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re) ≤ (L : ℝ) ^ (1 - σ) := by
  let B := 4 * overlapSum (sibuyaStep α) * (α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re)
  have hzeta_pos : 0 < (riemannZeta (1 + 2 * α - σ : ℂ)).re := by
    have h := riemannZeta_re_pos_of_gt_one (by linarith : 1 < 1 + 2 * α - σ)
    rwa [show ((1 + 2 * α - σ : ℝ) : ℂ) = (1 + 2 * α - σ : ℂ) by push_cast; ring] at h
  have hB_pos : 0 < B := mul_pos (mul_pos (by norm_num) (overlapSum_sibuyaStep_pos hα1))
    (mul_pos (sq_pos_of_pos (by linarith : 0 < α)) hzeta_pos)
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ1
  refine ⟨max 2 ⌈B ^ (1 - σ)⁻¹⌉₊, le_max_left 2 _, ?_⟩
  have hceil_le : B ^ (1 - σ)⁻¹ ≤ ((max 2 ⌈B ^ (1 - σ)⁻¹⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈B ^ (1 - σ)⁻¹⌉₊)
  exact (show B = (B ^ (1 - σ)⁻¹) ^ (1 - σ) by
    rw [← Real.rpow_mul hB_pos.le, inv_mul_cancel₀ h1mσ.ne', Real.rpow_one]).trans_le
    (Real.rpow_le_rpow (Real.rpow_pos_of_pos hB_pos _).le hceil_le h1mσ.le)

/-- Smallest integer $L \ge 2$ satisfying
$4 W(\pi_\alpha) \alpha^2 \zeta(1 + 2\alpha - \sigma) \le L^{1 - \sigma}$ for $0 < \sigma < 1$ and
$\sigma / 2 < \alpha < 1 / 2$. -/
noncomputable def smallestBlockSize (σ α : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_blockSize_ge hσ0 hσ1 hα0 hα1)

/-- Definitional expansion of `smallestBlockSize`. -/
theorem smallestBlockSize_def (σ α : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) :
    smallestBlockSize σ α hσ0 hσ1 hα0 hα1 =
      @Nat.find _ (Classical.decPred _) (exists_blockSize_ge hσ0 hσ1 hα0 hα1) := by rfl

/-- Specification of `smallestBlockSize`: it is at least $2$, satisfies the coarse-graining growth
threshold, and is minimal among all integers $M \ge 2$ with that property. -/
theorem smallestBlockSize_spec {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) :
    2 ≤ smallestBlockSize σ α hσ0 hσ1 hα0 hα1 ∧
      4 * overlapSum (sibuyaStep α) * (α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re) ≤
        (smallestBlockSize σ α hσ0 hσ1 hα0 hα1 : ℝ) ^ (1 - σ) ∧
      ∀ M : ℕ, 2 ≤ M →
        4 * overlapSum (sibuyaStep α) *
            (α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re) ≤ (M : ℝ) ^ (1 - σ) →
        smallestBlockSize σ α hσ0 hσ1 hα0 hα1 ≤ M := by
  classical
  rw [smallestBlockSize_def]
  have hspec := @Nat.find_spec _ (Classical.decPred _) (exists_blockSize_ge hσ0 hσ1 hα0 hα1)
  exact ⟨hspec.1, hspec.2, fun M hM2 hM ↦
    @Nat.find_min' _ (Classical.decPred _) (exists_blockSize_ge hσ0 hσ1 hα0 hα1) M ⟨hM2, hM⟩⟩

/-- Explicit upper bound $C_c(\sigma) \le 1 - (2 W(\pi_\alpha) (L - 1))^{-1} < 1$ for any block
size $L \ge 2$ with $4 W(\pi_\alpha) \alpha^2 \zeta(1 + 2\alpha - \sigma) \le L^{1 - \sigma}$. -/
theorem critC_le_one_sub_of_blockSize {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) {L : ℕ} (hL : 2 ≤ L)
    (hL_ge : 4 * overlapSum (sibuyaStep α) *
        (α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re) ≤ (L : ℝ) ^ (1 - σ)) :
    critC σ ≤ 1 - 1 / (2 * overlapSum (sibuyaStep α) * ((L : ℝ) - 1)) ∧
      1 - 1 / (2 * overlapSum (sibuyaStep α) * ((L : ℝ) - 1)) < 1 := by
  let W := overlapSum (sibuyaStep α); let A := α ^ 2 * (riemannZeta (1 + 2 * α - σ : ℂ)).re
  let B₀ := 1 - 1 / (2 * W * ((L : ℝ) - 1)); have hL1 : 1 ≤ L := by omega
  have hW_ge1 : 1 ≤ W := one_le_overlapSum_sibuyaStep hα1
  have hW_pos : 0 < W := zero_lt_one.trans_le hW_ge1
  have hLm1_ge1 : 1 ≤ (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast hL]
  have hLm1_pos : 0 < (L : ℝ) - 1 := zero_lt_one.trans_le hLm1_ge1
  have hden_ge2 : 2 ≤ 2 * W * ((L : ℝ) - 1) := by nlinarith
  have hB₀_ge_half : 1 / 2 ≤ B₀ := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden_ge2
    dsimp only [B₀]; linarith
  refine ⟨?_, sub_lt_self 1 (one_div_pos.mpr (by linarith))⟩
  by_contra hnot_le; have hgt : B₀ < critC σ := lt_of_not_ge hnot_le
  let C := (B₀ + critC σ) / 2
  have hB₀_lt_C : B₀ < C := by dsimp only [C]; linarith
  have hC_lt_crit : C < critC σ := by dsimp only [C]; linarith
  have hC1 : C ≤ 1 :=
    hC_lt_crit.le.trans ((critC_le_critCOriented σ).trans (critCOriented_le_one σ))
  have hC_ge_half : 1 / 2 ≤ C := hB₀_ge_half.trans hB₀_lt_C.le
  have hC0 : 0 < C := by linarith
  have hα_pos : 0 < α := by linarith
  have hα_lt1 : α < 1 := by linarith
  have hLpow_pos : 0 < (L : ℝ) ^ (1 - σ) :=
    zero_lt_one.trans_le (Real.one_le_rpow (by exact_mod_cast hL1) (sub_nonneg.mpr hσ1.le))
  have hdom_sum : Summable (fun r : ℕ+ ↦
      (C * (L : ℝ) ^ (1 - σ))⁻¹ * (sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ))) :=
    (summable_sibuyaStep_sq_mul_rpow hσ0 hα0 hα_lt1).mul_left _
  have hterm_nn : ∀ r : ℕ+, 0 ≤ sibuyaStep α r ^ 2 * (1 / blockLinkProb σ C L r - 1) := fun r ↦
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (one_le_one_div
      (blockLinkProb_pos hσ0 hC0 hC1 hL1 r) (blockLinkProb_le_one hσ0.le hC0.le hC1 L r)))
  have hterm_le : ∀ r : ℕ+, sibuyaStep α r ^ 2 * (1 / blockLinkProb σ C L r - 1) ≤
      (C * (L : ℝ) ^ (1 - σ))⁻¹ * (sibuyaStep α r ^ 2 * (r : ℝ) ^ (1 + σ)) := fun r ↦
    (mul_le_mul_of_nonneg_left (inv_blockLinkProb_sub_one_le hσ0.le hC0 hC1 hL1 r)
      (sq_nonneg _)).trans_eq (by ring)
  have hS_sum := Summable.of_nonneg_of_le hterm_nn hterm_le hdom_sum
  have hgood_lt : 1 - goodBlockProb σ C L < 1 / (2 * W) := by
    have hb := one_sub_pow_le_mul hC0.le hC1 (L - 1); rw [Nat.cast_sub hL1, Nat.cast_one] at hb
    have h1 : 1 - goodBlockProb σ C L ≤ ((L : ℝ) - 1) * (1 - C) := by
      linarith [goodBlockProb_ge_pow hσ0.le hC0.le hC1 hL1]
    have h2 : 1 - C < 1 / (2 * W * ((L : ℝ) - 1)) := by dsimp only [B₀] at hB₀_lt_C; linarith
    exact h1.trans_lt ((mul_lt_mul_of_pos_left h2 hLm1_pos).trans_eq
      (by field_simp [hW_pos.ne', hLm1_pos.ne']))
  have hcost_le : (∑' r : ℕ+, sibuyaStep α r ^ 2 * (1 / blockLinkProb σ C L r - 1)) ≤
      1 / (2 * W) := by
    have htsum1 := (hS_sum.tsum_le_tsum hterm_le hdom_sum).trans (tsum_mul_left.trans_le
      (mul_le_mul_of_nonneg_left (tsum_sibuyaStep_sq_mul_rpow_le hσ0 hα0 hα_lt1)
        (inv_nonneg.mpr (mul_pos hC0 hLpow_pos).le)))
    have hz := riemannZeta_re_pos_of_gt_one (by linarith : 1 < 1 + 2 * α - σ)
    rw [show ((1 + 2 * α - σ : ℝ) : ℂ) = (1 + 2 * α - σ : ℂ) by push_cast; ring] at hz
    have hinv := inv_anti₀ (by positivity : 0 < (1 / 2 : ℝ) * (L : ℝ) ^ (1 - σ))
      (mul_le_mul_of_nonneg_right hC_ge_half hLpow_pos.le)
    have htsum2 : (C * (L : ℝ) ^ (1 - σ))⁻¹ * A ≤ (2 * A) / (L : ℝ) ^ (1 - σ) :=
      (mul_le_mul_of_nonneg_right hinv (mul_nonneg (sq_nonneg α) hz.le)).trans_eq
        (by dsimp only [A]; field_simp [hLpow_pos.ne'])
    have htsum3 : (2 * A) / (L : ℝ) ^ (1 - σ) ≤ 1 / (2 * W) := by
      rw [div_le_div_iff₀ hLpow_pos (by positivity)]; dsimp only [W, A] at hL_ge ⊢; linarith
    exact htsum1.trans (htsum2.trans htsum3)
  have hsum_lt := (add_lt_add_of_lt_of_le hgood_lt hcost_le).trans_eq
    (by field_simp [hW_pos.ne']; ring : 1 / (2 * W) + 1 / (2 * W) = 1 / W)
  exact absurd (critC_le_of_block_second_moment hL1 hσ0 hC0 hC1
    (fun r ↦ sibuyaStep_nonneg hα_pos.le hα_lt1.le r) (hasSum_sibuyaStep hα_pos hα_lt1.le)
    (summable_renewalSeq_sibuyaStep_sq hα1) hS_sum
    ((mul_lt_mul_of_pos_left hsum_lt hW_pos).trans_eq (mul_one_div_cancel hW_pos.ne')))
    (not_le_of_gt hC_lt_crit)

/-- Explicit coarse-grained threshold bound for $0 < \sigma < 1$ and $\sigma / 2 < \alpha < 1 / 2$
at $L = \mathrm{smallestBlockSize}\,\sigma\,\alpha$:
$C_c(\sigma) \le 1 - (2 W(\pi_\alpha) (L - 1))^{-1} < 1$. -/
theorem critC_le_smallestBlockSize {σ α : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hα0 : σ / 2 < α) (hα1 : α < 1 / 2) :
    critC σ ≤ 1 - 1 / (2 * overlapSum (sibuyaStep α) *
        ((smallestBlockSize σ α hσ0 hσ1 hα0 hα1 : ℝ) - 1)) ∧
      1 - 1 / (2 * overlapSum (sibuyaStep α) *
        ((smallestBlockSize σ α hσ0 hσ1 hα0 hα1 : ℝ) - 1)) < 1 := by
  obtain ⟨hL2, hLge, _⟩ := smallestBlockSize_spec hσ0 hσ1 hα0 hα1
  exact critC_le_one_sub_of_blockSize hσ0 hσ1 hα0 hα1 hL2 hLge

/-- Strict sub-unity threshold theorem: $C_c(\sigma) < 1$ for every $0 < \sigma < 1$. -/
theorem critC_lt_one {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : critC σ < 1 := by
  have h := critC_le_smallestBlockSize hσ0 hσ1 (α := (σ + 1) / 4) (by linarith) (by linarith)
  exact h.1.trans_lt h.2

/-- Intended-domain coarse-graining witness at $\sigma = 3 / 4$, certifying nontrivial bounds
$(2 \zeta(7 / 4))^{-1} \le C_c(3 / 4) < 1$ in the regime $\sigma \in (1 / 2, 1)$ where single-site
bounds exceed $1$. -/
theorem block_coarse_graining_nonvacuous_witness :
    critC (3 / 4) < 1 ∧ 1 / (2 * (riemannZeta (7 / 4 : ℂ)).re) ≤ critC (3 / 4) := by
  refine ⟨critC_lt_one (by norm_num) (by norm_num), ?_⟩
  have hlow := critC_ge_inv_two_mul_zeta (by norm_num : (0 : ℝ) < 3 / 4)
  rwa [show (1 + ((3 / 4 : ℝ) : ℂ)) = (7 / 4 : ℂ) by norm_num, inv_eq_one_div] at hlow

end Papers.arxiv_2610_11872
