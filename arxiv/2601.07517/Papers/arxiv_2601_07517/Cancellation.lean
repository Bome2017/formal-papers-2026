module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Durea, Elena-Cristina Stamate,
   "Dually cone-boundedness of a set and applications", arXiv:2601.07517,
   https://arxiv.org/abs/2601.07517. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_07517.HyperbolicAndContinuity

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Conic Rådström Cancellation Rules and Converse Characterization (Section 3)

This module formalizes Section 3 (`Durea_Stamate_db_arxiv.tex:875-1118`) of Marius Durea and
Elena-Cristina Stamate, *"Dually cone-boundedness of a set and applications"*
(`arXiv:2601.07517v1`). It establishes conic Rådström-type cancellation laws for dually
cone-bounded sets, both sharp repairs of the interior-cone cancellation proposition, the dual-cone
support-infimum characterization, the pseudo-hyperbolic cancellation equivalence, and the converse
characterization showing that dually cone-boundedness is minimal for conic Rådström cancellation
when `\tilde{C}` is pseudo-hyperbolic.

## Main declarations

- `pr_Rad_conic_dual`: conic Rådström cancellation for dually `K`-bounded sets.
- `prop_canc_sol_minimality`: sharp interior-cone cancellation under `HasDuallyConeMinimality K C`.
- `prop_canc_sol_closure`: sharp interior-cone cancellation into `closure (conv B + int K)`.
- `lm_equi_star`: weak-star closed dual cone support-infimum characterization.
- `pr_equiv_ph2`: equivalence of cancellation with `\tilde{C}` and recession-cone inclusion when
  `\tilde{C}` is pseudo-hyperbolic.
- `pr_cancellation_iff_duallyConeBounded`: converse theorem characterizing dually `K`-boundedness
  via conic cancellation when `\tilde{C}` is pseudo-hyperbolic.

## Source correspondence

- `Durea_Stamate_db_arxiv.tex:886-897`: `pr_Rad_conic_dual`.
- `Durea_Stamate_db_arxiv.tex:949-961`: repaired in
  `prop_canc_sol_minimality` and `prop_canc_sol_closure`.
- `Durea_Stamate_db_arxiv.tex:1009-1018`: `lm_equi_star`.
- `Durea_Stamate_db_arxiv.tex:1037-1046`: `pr_equiv_ph2`.
- `Durea_Stamate_db_arxiv.tex:1074-1090`: `pr_cancellation_iff_duallyConeBounded`.

## Formalization Notes

- `Durea_Stamate_db_arxiv.tex:949-961`: the stated inclusion
  `A ⊆ conv B + int K` under dually `K`-boundedness alone does not hold when a functional in
  `K⁺ \ {0}` fails to attain its infimum on `C` (e.g., `A = {0}`, `B = {0}`, `C = (0, 1)` in `ℝ`
  with `K = [0, ∞)`). Formalized via the two sharp repairs `prop_canc_sol_minimality` (assuming
  `HasDuallyConeMinimality K C`) and `prop_canc_sol_closure` (concluding
  `A ⊆ closure (conv B + int K)`).
-/

@[expose] public section

namespace Papers.arxiv_2601_07517

open Filter Set Topology
open scoped Pointwise

section Cancellation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma mFun_cone_eq_zero (K : ProperCone ℝ X) {f : StrongDual ℝ X}
    (hf : f ∈ K.strongDual) : mFun (K : Set X) f = (0 : EReal) :=
  le_antisymm (by simpa using mFun_le_apply (xStar := f) K.zero_mem)
    (coe_le_mFun_iff.mpr fun _ hk ↦ hf hk)

private lemma mFun_antitone {M N : Set X} (h : M ⊆ N) (f : StrongDual ℝ X) :
    mFun N f ≤ mFun M f :=
  sInf_le_sInf (Set.image_mono h)

private lemma mFun_ball_zero_ge (ε : ℝ) (f : StrongDual ℝ X) :
    ((-(ε * ‖f‖) : ℝ) : EReal) ≤ mFun (Metric.ball (0 : X) ε) f := by
  refine coe_le_mFun_iff.mpr fun u hu ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hu
  have h1 : -(f u) ≤ ‖f u‖ := neg_le_abs (f u)
  have h2 : ‖f u‖ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
  have h3 : ‖f‖ * ‖u‖ ≤ ‖f‖ * ε := mul_le_mul_of_nonneg_left hu.le (norm_nonneg f)
  linarith

private lemma mFun_closure_convexHull_le {M N : Set X} (hN : N.Nonempty)
    (hsub : M ⊆ closure (convexHull ℝ N)) (f : StrongDual ℝ X) :
    mFun N f ≤ mFun M f := by
  rcases eq_or_ne (mFun N f) ⊥ with hbot | hnbot
  · rw [hbot]; exact bot_le
  · have hbdd : BddBelow (f '' N) := mFun_ne_bot_iff_bddBelow.mp hnbot
    rw [mFun_eq_coe_sInf hN hbdd]
    set α := sInf (f '' N)
    have hNsub : N ⊆ {z : X | α ≤ f z} := fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩
    have hconv : Convex ℝ {z : X | α ≤ f z} := by
      intro u hu v hv a b ha hb hab
      rw [Set.mem_ofPred_eq] at hu hv ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc
        α = a * α + b * α := by rw [← add_mul, hab, one_mul]
        _ ≤ a * f u + b * f v :=
            add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    have hcl : IsClosed {z : X | α ≤ f z} := isClosed_Ici.preimage f.continuous
    have hcl_sub : closure (convexHull ℝ N) ⊆ {z : X | α ≤ f z} :=
      closure_minimal (convexHull_min hNsub hconv) hcl
    exact coe_le_mFun_iff.mpr fun x hx ↦ hcl_sub (hsub hx)

private lemma mem_strongDual_of_forall_add_cone_gt {L : ProperCone ℝ X} {B : Set X}
    (hB : B.Nonempty) {f : StrongDual ℝ X} {α : ℝ}
    (hf : ∀ y ∈ B + (L : Set X), α < f y) :
    f ∈ L.strongDual := by
  obtain ⟨b₀, hb₀⟩ := hB
  intro k hk
  by_contra! hneg
  obtain ⟨n, hn⟩ := exists_nat_gt ((f b₀ - α) / (-f k))
  have hlt :=
    hf (b₀ + (n : ℝ) • k) ⟨b₀, hb₀, (n : ℝ) • k, L.smul_mem hk (Nat.cast_nonneg n), rfl⟩
  rw [map_add, map_smul, smul_eq_mul] at hlt
  have hgt : f b₀ - α < (n : ℝ) * (-f k) := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
  linarith

private lemma mFun_le_of_add_subset_closure {K : ProperCone ℝ X} {A B C : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hCdu : IsDuallyConeBounded K C)
    (hinc : A + C ⊆ closure (C + B + (K : Set X)))
    {f : StrongDual ℝ X} (hf : f ∈ K.strongDual) :
    mFun B f ≤ mFun A f := by
  rcases eq_or_ne (mFun B f) ⊥ with hbot | hBnbot
  · rw [hbot]; exact bot_le
  · have hCnbot : mFun C f ≠ ⊥ := mFun_ne_bot_iff_bddBelow.mpr (hCdu f hf)
    have hBcoe : ((mFun B f).toReal : EReal) = mFun B f :=
      EReal.coe_toReal (mFun_ne_top hB f) hBnbot
    have hCcoe : ((mFun C f).toReal : EReal) = mFun C f :=
      EReal.coe_toReal (mFun_ne_top hC f) hCnbot
    set β := (mFun B f).toReal
    set γ := (mFun C f).toReal
    have hstep : ∀ ε : ℝ, 0 < ε →
        ((γ + β - ε * ‖f‖ : ℝ) : EReal) ≤ mFun A f + (γ : EReal) := by
      intro ε hε
      have hsub_ball : A + C ⊆ C + B + (K : Set X) + Metric.ball (0 : X) ε := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hinc hx) ε hε
        refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
        rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm]
        exact hxy
      have hle := mFun_antitone hsub_ball f
      have hCB_ne : (C + B).Nonempty := hC.add hB
      have hCBK_ne : (C + B + (K : Set X)).Nonempty := hCB_ne.add K.nonempty
      have hball_ne : (Metric.ball (0 : X) ε).Nonempty := Metric.nonempty_ball.mpr hε
      rw [mFun_add hA hC f, mFun_add hCBK_ne hball_ne f, mFun_add hCB_ne K.nonempty f,
        mFun_add hC hB f, mFun_cone_eq_zero K hf, add_zero, ← hBcoe, ← hCcoe] at hle
      have hlo : ((γ + β - ε * ‖f‖ : ℝ) : EReal) ≤
          (γ : EReal) + (β : EReal) + mFun (Metric.ball (0 : X) ε) f := by
        have h1 : (γ : EReal) + (β : EReal) + ((-(ε * ‖f‖) : ℝ) : EReal) ≤
            (γ : EReal) + (β : EReal) + mFun (Metric.ball (0 : X) ε) f :=
          add_le_add_right (mFun_ball_zero_ge ε f) _
        calc
          ((γ + β - ε * ‖f‖ : ℝ) : EReal)
              = (γ : EReal) + (β : EReal) + ((-(ε * ‖f‖) : ℝ) : EReal) := by
                rw [← EReal.coe_add, ← EReal.coe_add, sub_eq_add_neg]
          _ ≤ (γ : EReal) + (β : EReal) + mFun (Metric.ball (0 : X) ε) f := h1
      exact hlo.trans hle
    have hAnbot : mFun A f ≠ ⊥ := by
      intro hbot
      have h1 := hstep 1 zero_lt_one
      rw [hbot, EReal.bot_add] at h1
      exact EReal.coe_ne_bot _ (le_bot_iff.mp h1)
    have hAcoe : ((mFun A f).toReal : EReal) = mFun A f :=
      EReal.coe_toReal (mFun_ne_top hA f) hAnbot
    set α := (mFun A f).toReal
    have hreal : ∀ ε : ℝ, 0 < ε → β ≤ α + ε * ‖f‖ := by
      intro ε hε
      have h1 := hstep ε hε
      rw [← hAcoe, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      linarith
    have hle_real : β ≤ α := by
      rcases eq_or_lt_of_le (norm_nonneg f) with h0 | hpos
      · simpa [← h0] using hreal 1 zero_lt_one
      · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        have h1 := hreal (δ / ‖f‖) (div_pos hδ hpos)
        rwa [div_mul_cancel₀ _ hpos.ne'] at h1
    rw [← hBcoe, ← hAcoe, EReal.coe_le_coe_iff]
    exact hle_real

/-- Conic Rådström cancellation rule for dually `K`-bounded sets: if `A, B, C` are nonempty,
`C` is dually `K`-bounded, and `A + C ⊆ closure (C + B + K)`, then `A ⊆ tilde K B`. -/
theorem pr_Rad_conic_dual (K : ProperCone ℝ X) {A B C : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hCdu : IsDuallyConeBounded K C)
    (hinc : A + C ⊆ closure (C + B + (K : Set X))) :
    A ⊆ tilde K B := by
  intro x hxA
  by_contra hxnot
  obtain ⟨f, α, hfx, hf_tilde⟩ :=
    geometric_hahn_banach_point_closed (convex_tilde K B) (isClosed_tilde K B) hxnot
  have hfK : f ∈ K.strongDual := mem_strongDual_of_forall_add_cone_gt hB
    fun y hy ↦ hf_tilde y (add_cone_subset_tilde K B hy)
  have hm_le : mFun B f ≤ mFun A f := mFun_le_of_add_subset_closure hA hB hC hCdu hinc hfK
  have hB_ge : (α : EReal) ≤ mFun B f :=
    coe_le_mFun_iff.mpr fun b hb ↦ (hf_tilde b (subset_tilde K B hb)).le
  have hA_lt : mFun A f < (α : EReal) :=
    (mFun_le_apply hxA).trans_lt (EReal.coe_lt_coe_iff.mpr hfx)
  exact hA_lt.not_ge (hB_ge.trans hm_le)

private lemma cone_add_interior_subset_interior (K : ProperCone ℝ X) :
    (K : Set X) + interior (K : Set X) ⊆ interior (K : Set X) := by
  rintro _ ⟨k, hk, u, hu, rfl⟩
  have hopen : IsOpen ((fun x : X ↦ x - k) ⁻¹' interior (K : Set X)) :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hsub : (fun x : X ↦ x - k) ⁻¹' interior (K : Set X) ⊆ (K : Set X) := by
    intro x hx
    simpa [sub_add_cancel] using K.add_mem (interior_subset hx) hk
  exact interior_maximal hsub hopen (by simpa [add_sub_cancel_left] using hu)

private lemma smul_mem_interior_of_pos {K : ProperCone ℝ X} {t : ℝ} (ht : 0 < t)
    {u : X} (hu : u ∈ interior (K : Set X)) :
    t • u ∈ interior (K : Set X) := by
  have hopen : IsOpen ((fun x : X ↦ t⁻¹ • x) ⁻¹' interior (K : Set X)) :=
    isOpen_interior.preimage (continuous_const_smul t⁻¹)
  have hsub : (fun x : X ↦ t⁻¹ • x) ⁻¹' interior (K : Set X) ⊆ (K : Set X) := by
    intro x hx
    have hx' : t • (t⁻¹ • x) ∈ (K : Set X) := K.smul_mem (interior_subset hx) ht.le
    simpa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] using hx'
  refine interior_maximal hsub hopen ?_
  simpa [Set.mem_preimage, smul_smul, inv_mul_cancel₀ ht.ne', one_smul] using hu

private lemma pos_of_mem_strongDual_of_mem_interior {K : ProperCone ℝ X}
    {xStar : StrongDual ℝ X} (hx : xStar ∈ K.strongDual) (hx0 : xStar ≠ 0)
    {u : X} (hu : u ∈ interior (K : Set X)) :
    0 < xStar u := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  have hex : ∃ y : X, xStar y ≠ 0 := by
    by_contra! hall
    exact hx0 (ContinuousLinearMap.ext hall)
  obtain ⟨y, hy⟩ := hex
  let v : X := if 0 < xStar y then -y else y
  have hv_neg : xStar v < 0 := by
    dsimp only [v]
    split_ifs with hypos
    · rw [map_neg]; linarith
    · exact lt_of_le_of_ne (not_lt.mp hypos) hy
  have hv0 : v ≠ 0 := fun hzero ↦ by rw [hzero, map_zero] at hv_neg; exact lt_irrefl 0 hv_neg
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := r / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  have hmem_ball : u + t • v ∈ Metric.ball u r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hcalc : t * ‖v‖ = r / 2 := by dsimp only [t]; field_simp
    linarith
  have hnonneg : 0 ≤ xStar (u + t • v) := hx (hball hmem_ball)
  rw [map_add, map_smul, smul_eq_mul] at hnonneg
  have hmul_neg : t * xStar v < 0 := mul_neg_of_pos_of_neg ht hv_neg
  linarith

/-- Sharp interior-cone cancellation under dually `K`-minimality of `C`: if `int K` is nonempty,
`C` has the dually `K`-minimality property, and `A + C ⊆ C + B + int K`, then
`A ⊆ convexHull ℝ B + int K`. -/
theorem prop_canc_sol_minimality (K : ProperCone ℝ X) {A B C : Set X}
    (hint : (interior (K : Set X)).Nonempty)
    (hCmin : HasDuallyConeMinimality K C)
    (hinc : A + C ⊆ C + B + interior (K : Set X)) :
    A ⊆ convexHull ℝ B + interior (K : Set X) := by
  intro a ha
  by_contra ha_not
  let S : Set X := convexHull ℝ B + interior (K : Set X)
  have hS_conv : Convex ℝ S := (convex_convexHull ℝ B).add K.convex.interior
  have hS_open : IsOpen S := isOpen_interior.add_left
  obtain ⟨xStar, hx_lt⟩ := geometric_hahn_banach_point_open hS_conv hS_open ha_not
  obtain ⟨c_any, hc_any, _⟩ := hCmin.2 0 K.strongDual.zero_mem
  obtain ⟨_, ⟨c₁, _, b₀, hb₀, rfl⟩, _, _, _⟩ := hinc ⟨a, ha, c_any, hc_any, rfl⟩
  obtain ⟨u₀, hu₀⟩ := hint
  have hx0 : xStar ≠ 0 := by
    intro h0
    have hlt := hx_lt (b₀ + u₀) ⟨b₀, subset_convexHull ℝ B hb₀, u₀, hu₀, rfl⟩
    simp [h0] at hlt
  have hxK : xStar ∈ K.strongDual := by
    intro k hk
    by_contra! hneg
    obtain ⟨n, hn⟩ := exists_nat_gt ((xStar b₀ + xStar u₀ - xStar a) / (-xStar k))
    have huk : (n : ℝ) • k + u₀ ∈ interior (K : Set X) :=
      cone_add_interior_subset_interior K
        ⟨(n : ℝ) • k, K.smul_mem hk (Nat.cast_nonneg n), u₀, hu₀, rfl⟩
    have hlt := hx_lt (b₀ + ((n : ℝ) • k + u₀)) ⟨b₀, subset_convexHull ℝ B hb₀, _, huk, rfl⟩
    rw [map_add, map_add, map_smul, smul_eq_mul] at hlt
    have hgt : xStar b₀ + xStar u₀ - xStar a < (n : ℝ) * (-xStar k) :=
      (div_lt_iff₀ (neg_pos.mpr hneg)).mp hn
    linarith
  have hxu₀ : 0 < xStar u₀ := pos_of_mem_strongDual_of_mem_interior hxK hx0 hu₀
  have hB_le : ∀ b ∈ B, xStar a ≤ xStar b := by
    intro b hb
    by_contra! hlt
    let t : ℝ := (xStar a - xStar b) / (2 * xStar u₀)
    have ht : 0 < t := div_pos (sub_pos.mpr hlt) (by positivity)
    have htu₀ : t • u₀ ∈ interior (K : Set X) := smul_mem_interior_of_pos ht hu₀
    have hsep := hx_lt (b + t • u₀) ⟨b, subset_convexHull ℝ B hb, t • u₀, htu₀, rfl⟩
    rw [map_add, map_smul, smul_eq_mul] at hsep
    have hcalc : t * xStar u₀ = (xStar a - xStar b) / 2 := by dsimp [t]; field_simp
    linarith
  obtain ⟨c₀, hc₀, hc₀_min⟩ := hCmin.2 xStar hxK
  obtain ⟨_, ⟨c₂, hc₂, b₂, hb₂, rfl⟩, k₂, hk₂, heq⟩ := hinc ⟨a, ha, c₀, hc₀, rfl⟩
  have hk₂_pos : 0 < xStar k₂ := pos_of_mem_strongDual_of_mem_interior hxK hx0 hk₂
  have hc_le : xStar c₀ ≤ xStar c₂ := hc₀_min c₂ hc₂
  have hb_le : xStar a ≤ xStar b₂ := hB_le b₂ hb₂
  have hmap := congrArg xStar heq
  rw [map_add, map_add, map_add] at hmap
  linarith

/-- Sharp interior-cone cancellation into the closure: if `int K` is nonempty, `A, B, C` are
nonempty, `C` is dually `K`-bounded, and `A + C ⊆ C + B + int K`, then
`A ⊆ closure (convexHull ℝ B + int K)`. -/
theorem prop_canc_sol_closure (K : ProperCone ℝ X) {A B C : Set X}
    (hint : (interior (K : Set X)).Nonempty)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hCdu : IsDuallyConeBounded K C)
    (hinc : A + C ⊆ C + B + interior (K : Set X)) :
    A ⊆ closure (convexHull ℝ B + interior (K : Set X)) := by
  have hinc' : A + C ⊆ closure (C + B + (K : Set X)) := by
    refine hinc.trans ((add_subset_add_left interior_subset).trans subset_closure)
  have htilde : A ⊆ tilde K B := pr_Rad_conic_dual K hA hB hC hCdu hinc'
  have hK_cl : (K : Set X) ⊆ closure (interior (K : Set X)) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hint, K.isClosed.closure_eq]
  have hBK : B + (K : Set X) ⊆ closure (convexHull ℝ B + interior (K : Set X)) := by
    rintro _ ⟨b, hb, k, hk, rfl⟩
    have hmem : b + k ∈ convexHull ℝ B + closure (interior (K : Set X)) :=
      ⟨b, subset_convexHull ℝ B hb, k, hK_cl hk, rfl⟩
    have hcl_eq : closure (convexHull ℝ B + closure (interior (K : Set X))) =
        closure (convexHull ℝ B + interior (K : Set X)) := by
      rw [add_comm (convexHull ℝ B), closure_add_closure_left, add_comm]
    exact hcl_eq ▸ subset_closure hmem
  have hS_conv : Convex ℝ (closure (convexHull ℝ B + interior (K : Set X))) :=
    ((convex_convexHull ℝ B).add K.convex.interior).closure
  exact htilde.trans (closure_minimal (convexHull_min hBK hS_conv) isClosed_closure)

/-- Dual-cone support-infimum characterization: for nonempty sets `A, B` and a weak-star closed
pointed cone `E ⊆ X*`, `mFun B x* ≤ mFun A x*` for all `x* ∈ E` iff
`A ⊆ closure (convexHull ℝ (B + E⁺))`. -/
theorem lm_equi_star {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    {E : PointedCone ℝ (StrongDual ℝ X)} (hE : IsWeakStarClosed (E : Set (StrongDual ℝ X))) :
    (∀ xStar ∈ E, mFun B xStar ≤ mFun A xStar) ↔
      A ⊆ closure (convexHull ℝ (B + (predualCone (E : Set (StrongDual ℝ X)) : Set X))) := by
  set L : ProperCone ℝ X := predualCone (E : Set (StrongDual ℝ X))
  set S : Set X := closure (convexHull ℝ (B + (L : Set X)))
  constructor
  · intro h a ha
    by_contra ha_not
    obtain ⟨xStar, α, hx_a, hx_S⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure ha_not
    have hx_bip : xStar ∈ bipolarDualCone (E : Set (StrongDual ℝ X)) := by
      change xStar ∈ L.strongDual
      exact mem_strongDual_of_forall_add_cone_gt hB fun y hy ↦
        hx_S y (subset_closure (subset_convexHull ℝ _ hy))
    have hxE : xStar ∈ E := by
      have heq := weakStarBipolar_of_isWeakStarClosed E hE
      rw [← SetLike.mem_coe, ← heq, SetLike.mem_coe]
      exact hx_bip
    have hm := h xStar hxE
    have hB_ge : (α : EReal) ≤ mFun B xStar := coe_le_mFun_iff.mpr fun b hb ↦ by
      have hbS : b ∈ S :=
        subset_closure (subset_convexHull ℝ _ ⟨b, hb, 0, L.zero_mem, add_zero b⟩)
      exact (hx_S b hbS).le
    have hA_lt : mFun A xStar < (α : EReal) :=
      (mFun_le_apply ha).trans_lt (EReal.coe_lt_coe_iff.mpr hx_a)
    exact hA_lt.not_ge (hB_ge.trans hm)
  · intro hsub xStar hxE
    have hLsub : B + (L : Set X) ⊆ S := fun y hy ↦ subset_closure (subset_convexHull ℝ _ hy)
    rcases eq_or_ne (mFun B xStar) ⊥ with hbot | hnbot
    · rw [hbot]; exact bot_le
    · have hbddB : BddBelow (xStar '' B) := mFun_ne_bot_iff_bddBelow.mp hnbot
      have hBL : BddBelow (xStar '' (B + (L : Set X))) := by
        refine ⟨sInf (xStar '' B), ?_⟩
        rintro _ ⟨_, ⟨b, hb, m, hm, rfl⟩, rfl⟩
        rw [map_add]
        have hm0 : 0 ≤ xStar m := hm hxE
        linarith [csInf_le hbddB ⟨b, hb, rfl⟩]
      have hB_le_BL : mFun B xStar ≤ mFun (B + (L : Set X)) xStar := by
        rw [mFun_add hB L.nonempty xStar]
        have hL_ge : (0 : EReal) ≤ mFun (L : Set X) xStar :=
          coe_le_mFun_iff.mpr fun m hm ↦ hm hxE
        simpa using add_le_add_right hL_ge (mFun B xStar)
      have hBL_le_A : mFun (B + (L : Set X)) xStar ≤ mFun A xStar := by
        have hS_le : mFun (B + (L : Set X)) xStar ≤ mFun A xStar :=
          mFun_closure_convexHull_le (hB.add L.nonempty) hsub xStar
        rcases eq_or_ne (mFun A xStar) ⊥ with hAbot | hAnbot
        · rw [hAbot] at hS_le
          have hbot_eq : mFun (B + (L : Set X)) xStar = ⊥ := le_bot_iff.mp hS_le
          exact absurd hbot_eq (mFun_ne_bot_iff_bddBelow.mpr hBL)
        · have hbddA : BddBelow (xStar '' A) := mFun_ne_bot_iff_bddBelow.mp hAnbot
          rw [mFun_eq_coe_sInf (hB.add L.nonempty) hBL, mFun_eq_coe_sInf hA hbddA,
            EReal.coe_le_coe_iff]
          refine le_csInf (hA.image (⇑xStar)) ?_
          rintro _ ⟨a, ha, rfl⟩
          have hmem := coe_le_mFun_iff.mp
            ((mFun_eq_coe_sInf (hB.add L.nonempty) hBL).symm.trans_le hS_le) a ha
          exact hmem
      exact hB_le_BL.trans hBL_le_A

private lemma add_subset_clConv_add_tilde_iff (K : ProperCone ℝ X) (A B C : Set X) :
    A + C ⊆ closure (convexHull ℝ (B + tilde K C)) ↔
      A + tilde K C ⊆ closure (convexHull ℝ (B + tilde K C)) := by
  let S : Set X := closure (convexHull ℝ (B + tilde K C))
  constructor
  · intro hAC
    have hSK : S + (K : Set X) = S := by
      have hS_eq : S = tilde K (B + tilde K C) := by
        rw [tilde_def, add_assoc, tilde_add_cone]
      rw [hS_eq, tilde_add_cone]
    rintro _ ⟨a, ha, y, hy, rfl⟩
    let T : Set X := {z : X | a + z ∈ S}
    have hT_closed : IsClosed T :=
      isClosed_closure.preimage (continuous_const.add continuous_id)
    have hT_conv : Convex ℝ T := by
      intro z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum
      change a + (c₁ • z₁ + c₂ • z₂) ∈ S
      have heq : a + (c₁ • z₁ + c₂ • z₂) = c₁ • (a + z₁) + c₂ • (a + z₂) := by
        calc
          a + (c₁ • z₁ + c₂ • z₂) = (c₁ + c₂) • a + (c₁ • z₁ + c₂ • z₂) := by
              rw [hsum, one_smul]
          _ = c₁ • (a + z₁) + c₂ • (a + z₂) := by
              rw [add_smul, smul_add, smul_add]; abel
      rw [heq]
      exact (convex_convexHull ℝ _).closure hz₁ hz₂ hc₁ hc₂ hsum
    have hCK_T : C + (K : Set X) ⊆ T := by
      rintro _ ⟨c, hc, k, hk, rfl⟩
      change a + (c + k) ∈ S
      rw [← add_assoc, ← hSK]
      exact ⟨a + c, hAC ⟨a, ha, c, hc, rfl⟩, k, hk, rfl⟩
    exact closure_minimal (convexHull_min hCK_T hT_conv) hT_closed hy
  · intro hAtC
    exact (add_subset_add_left (subset_tilde K C)).trans hAtC

private lemma ereal_add_coe_le_add_coe_iff {u v : EReal} (γ : ℝ) :
    u + (γ : EReal) ≤ v + (γ : EReal) ↔ u ≤ v :=
  (EReal.addLECancellable_coe γ).add_le_add_iff_right

/-- Pseudo-hyperbolic cancellation equivalence: if `C` is nonempty and `tilde K C` is
pseudo-hyperbolic, then `A + C ⊆ closure (convexHull ℝ (B + tilde K C))` iff
`A ⊆ closure (convexHull ℝ (B + rec (tilde K C)))`. -/
theorem pr_equiv_ph2 (K : ProperCone ℝ X) (A B : Set X) {C : Set X}
    (hC : C.Nonempty) (hph : IsPseudoHyperbolic (tilde K C)) :
    A + C ⊆ closure (convexHull ℝ (B + tilde K C)) ↔
      A ⊆ closure (convexHull ℝ (B + (Set.recessionCone ℝ (tilde K C) : Set X))) := by
  have hCtilde : (tilde K C).Nonempty := (tilde_nonempty_iff K C).mpr hC
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  · rcases B.eq_empty_or_nonempty with rfl | hBne
    · have h1 : ¬ (A + C ⊆ closure (convexHull ℝ (∅ + tilde K C))) := fun h ↦ by
        obtain ⟨a, ha⟩ := hAne
        obtain ⟨c, hc⟩ := hC
        have hmem := h ⟨a, ha, c, hc, rfl⟩
        simp at hmem
      have h2 : ¬ (A ⊆ closure (convexHull ℝ (∅ +
          (Set.recessionCone ℝ (tilde K C) : Set X)))) := fun h ↦ by
        obtain ⟨a, ha⟩ := hAne
        have hmem := h ha
        simp at hmem
      exact iff_of_false h1 h2
    · let E : PointedCone ℝ (StrongDual ℝ X) :=
        { carrier := {f : StrongDual ℝ X | -f ∈ barrierCone (tilde K C)}
          zero_mem' := ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
          add_mem' := fun {f g} hf hg ↦ by
            change -(f + g) ∈ barrierCone (tilde K C)
            rw [neg_add]
            exact (barrierCone (tilde K C)).add_mem hf hg
          smul_mem' := fun c {f} hf ↦ by
            change -((c : ℝ) • f) ∈ barrierCone (tilde K C)
            rw [← smul_neg (c : ℝ) f]
            exact (barrierCone (tilde K C)).smul_mem c.2 hf }
      have hE_ws : IsWeakStarClosed (E : Set (StrongDual ℝ X)) := by
        rw [isWeakStarClosed_def]
        have hbar := (isPseudoHyperbolic_iff.mp hph)
        have himg : StrongDual.toWeakDual '' (E : Set (StrongDual ℝ X)) =
            ⋂ v : ↥(Set.recessionCone ℝ (tilde K C) : Set X),
              {w : WeakDual ℝ X | 0 ≤ w v.1} := by
          ext w
          simp only [Set.mem_image, SetLike.mem_coe, Set.mem_iInter,
            Set.mem_ofPred_eq, Subtype.forall]
          constructor
          · rintro ⟨f, hf, rfl⟩ v hv
            have hmem : -f ∈ (barrierCone (tilde K C) : Set (StrongDual ℝ X)) := hf
            rw [hbar] at hmem
            have hle := hmem hv
            change -(f v) ≤ 0 at hle
            change 0 ≤ f v
            linarith
          · intro hw
            refine ⟨w.toStrongDual, ?_, rfl⟩
            change -w.toStrongDual ∈ (barrierCone (tilde K C) : Set (StrongDual ℝ X))
            rw [hbar]
            intro v hv
            change -(w v) ≤ 0
            linarith [hw v hv]
        rw [himg]
        exact isClosed_iInter fun v ↦ isClosed_Ici.preimage (WeakDual.eval_continuous v.1)
      have hpre_rec : (predualCone (E : Set (StrongDual ℝ X)) : Set X) =
          (Set.recessionCone ℝ (tilde K C) : Set X) := by
        rw [← negPredualCone_barrierCone hCtilde (isClosed_tilde K C) (convex_tilde K C)]
        ext v
        simp only [SetLike.mem_coe, mem_predualCone, mem_negPredualCone]
        constructor
        · intro hv f hf
          have hneg : -f ∈ E := show -(-f) ∈ barrierCone (tilde K C) by simpa using hf
          have hle := hv hneg
          simpa using hle
        · intro hv f hf
          have hmem : -f ∈ barrierCone (tilde K C) := hf
          have hle := hv hmem
          simpa using hle
      have h_step1 := add_subset_clConv_add_tilde_iff K A B C
      have h_step2 :
          A + tilde K C ⊆ closure (convexHull ℝ (B + tilde K C)) ↔
            ∀ f : StrongDual ℝ X,
              mFun B f + mFun (tilde K C) f ≤ mFun A f + mFun (tilde K C) f := by
        constructor
        · intro hsub f
          rw [← mFun_add hBne hCtilde f, ← mFun_add hAne hCtilde f]
          exact mFun_closure_convexHull_le (hBne.add hCtilde) hsub f
        · intro hm x hx
          by_contra hx_not
          obtain ⟨f, α, hfx, hfS⟩ := geometric_hahn_banach_point_closed
            (convex_convexHull ℝ _).closure isClosed_closure hx_not
          have h1 := hm f
          rw [← mFun_add hBne hCtilde f, ← mFun_add hAne hCtilde f] at h1
          have hlo : (α : EReal) ≤ mFun (B + tilde K C) f :=
            coe_le_mFun_iff.mpr fun z hz ↦
              (hfS z (subset_closure (subset_convexHull ℝ _ hz))).le
          have hhi : mFun (A + tilde K C) f < (α : EReal) :=
            (mFun_le_apply hx).trans_lt (EReal.coe_lt_coe_iff.mpr hfx)
          exact hhi.not_ge (hlo.trans h1)
      have h_step3 :
          (∀ f : StrongDual ℝ X,
              mFun B f + mFun (tilde K C) f ≤ mFun A f + mFun (tilde K C) f) ↔
            ∀ f ∈ E, mFun B f ≤ mFun A f := by
        constructor
        · intro h f hf
          have hneg : -f ∈ barrierCone (tilde K C) := hf
          have hbdd : BddBelow (f '' tilde K C) := by
            obtain ⟨M, hM⟩ := hneg
            refine ⟨-M, ?_⟩
            rintro _ ⟨y, hy, rfl⟩
            have hle := hM ⟨y, hy, rfl⟩
            change -(f y) ≤ M at hle
            linarith
          have hnbot : mFun (tilde K C) f ≠ ⊥ := mFun_ne_bot_iff_bddBelow.mpr hbdd
          have hcoe : ((mFun (tilde K C) f).toReal : EReal) = mFun (tilde K C) f :=
            EReal.coe_toReal (mFun_ne_top hCtilde f) hnbot
          have h1 := h f
          rw [← hcoe, ereal_add_coe_le_add_coe_iff] at h1
          exact h1
        · intro h f
          by_cases hfE : f ∈ E
          · exact add_le_add_left (h f hfE) _
          · have hnbdd : ¬ BddBelow (f '' tilde K C) := by
              rintro ⟨m, hm⟩
              apply hfE
              refine ⟨-m, ?_⟩
              rintro _ ⟨y, hy, rfl⟩
              change -(f y) ≤ -m
              linarith [hm ⟨y, hy, rfl⟩]
            have hbot : mFun (tilde K C) f = ⊥ := by
              by_contra hne
              exact hnbdd (mFun_ne_bot_iff_bddBelow.mp hne)
            rw [hbot, EReal.add_bot, EReal.add_bot]
      have h_step4 := lm_equi_star hAne hBne hE_ws
      rw [hpre_rec] at h_step4
      exact h_step1.trans (h_step2.trans (h_step3.trans h_step4))

/-- Converse cancellation theorem: when `C` is nonempty and `tilde K C` is pseudo-hyperbolic,
the conic cancellation property with `tilde K C` holds for all nonempty `A, B` iff `C` is dually
`K`-bounded. -/
theorem pr_cancellation_iff_duallyConeBounded (K : ProperCone ℝ X) {C : Set X}
    (hC : C.Nonempty) (hph : IsPseudoHyperbolic (tilde K C)) :
    (∀ A B : Set X, A.Nonempty → B.Nonempty →
        A + tilde K C ⊆ closure (convexHull ℝ (B + tilde K C + (K : Set X))) →
        A ⊆ tilde K B) ↔
      IsDuallyConeBounded K C := by
  constructor
  · intro h
    let A : Set X := (Set.recessionCone ℝ (tilde K C) : Set X)
    let B : Set X := ({0} : Set X)
    have hAne : A.Nonempty := ⟨0, (Set.recessionCone ℝ (tilde K C)).zero_mem⟩
    have hBne : B.Nonempty := Set.singleton_nonempty 0
    have hself : A ⊆ closure (convexHull ℝ (B + (Set.recessionCone ℝ (tilde K C) : Set X))) := by
      have hBA : B + A = A := zero_add A
      rw [hBA]
      exact (subset_convexHull ℝ A).trans subset_closure
    have hAC : A + C ⊆ closure (convexHull ℝ (B + tilde K C)) :=
      (pr_equiv_ph2 K A B hC hph).mpr hself
    have hAtC : A + tilde K C ⊆ closure (convexHull ℝ (B + tilde K C)) :=
      (add_subset_clConv_add_tilde_iff K A B C).mp hAC
    have hAtCK : A + tilde K C ⊆ closure (convexHull ℝ (B + tilde K C + (K : Set X))) := by
      rwa [add_assoc B, tilde_add_cone]
    have hAK : A ⊆ (K : Set X) := by
      rw [← tilde_singleton_zero K]
      exact h A B hAne hBne hAtCK
    have hrec_eq : (Set.recessionCone ℝ (tilde K C) : Set X) = (K : Set X) :=
      Subset.antisymm hAK (cone_subset_recessionCone_tilde K C)
    exact (cor_db_ph K hC).mpr ⟨hrec_eq, hph⟩
  · intro hCdu A B hA hB hinc
    have hCtilde : (tilde K C).Nonempty := (tilde_nonempty_iff K C).mpr hC
    have hCtilde_du : IsDuallyConeBounded K (tilde K C) :=
      (isDuallyConeBounded_tilde_iff K C).mpr hCdu
    have hconv_eq : convexHull ℝ (B + tilde K C + (K : Set X)) =
        tilde K C + convexHull ℝ B + (K : Set X) := by
      rw [convexHull_add, convexHull_add, (convex_tilde K C).convexHull_eq,
        K.convex.convexHull_eq, add_comm (convexHull ℝ B) (tilde K C)]
    rw [hconv_eq] at hinc
    have hsub := pr_Rad_conic_dual K hA hB.convexHull hCtilde hCtilde_du hinc
    have hconv_sub : convexHull ℝ B ⊆ tilde K B :=
      convexHull_min (subset_tilde K B) (convex_tilde K B)
    exact hsub.trans ((tilde_mono hconv_sub).trans (tilde_idem K B).le)

end Cancellation

end Papers.arxiv_2601_07517
