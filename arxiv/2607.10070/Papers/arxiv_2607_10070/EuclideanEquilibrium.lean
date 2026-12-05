module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Chacón-Rivera, "Characterization of
   bichromatic maximum-sum matchings of points and matching equilibrium", arXiv:2607.10070,
   https://arxiv.org/abs/2607.10070. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10070.Defs
public import Papers.arxiv_2607_10070.Equilibrium
public import Papers.arxiv_2607_10070.PlaneLevelSets
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Euclidean Matching Equilibrium

Formalization under standard Lean axioms of the Euclidean distance equilibrium characterization
of Oscar Chacón-Rivera's `arXiv:2607.10070`, covering single-location collapse, two-location
distance-difference level-set conditions, the collinear linear-separation and disjoint
convex-hull-interior characterizations for configurations with at least three distinct locations in
each color class, and concrete equilibrium and non-equilibrium witnesses.

## Main declarations

- `isBalancedMatching_dist_of_subsingleton_red`,
  `isBalancedMatching_dist_of_subsingleton_blue`: single-location collapse implies Euclidean
  equilibrium.
- `isBalancedMatching_dist_iff_blue_mem_levelSet_of_two_red`,
  `isBalancedMatching_dist_iff_red_mem_levelSet_of_two_blue`: level-set characterizations when one
  color class has at most two locations.
- `isBalancedMatching_dist_iff_collinear_linearlySeparated`,
  `isBalancedMatching_dist_iff_collinear_disjoint_convexHull_interiors`: when both color classes
  have at least three distinct locations, Euclidean equilibrium is equivalent to common
  collinearity together with linear separation (equivalently, disjoint convex-hull interiors along
  the supporting line).
- `witness_balanced_euclidean_three`, `witness_not_balanced_euclidean_interleaved`,
  `witness_balanced_sqDist_orthogonal`: concrete non-degenerate Euclidean and squared Euclidean
  configurations verifying equilibrium and non-equilibrium behavior.

## Source correspondence

- `main.tex`: Subsubsection `\label{subsubsec:bic-2-2}`
  (single-location collapse remarks, two-location level-set remarks, and
  `\label{thm:balance-euclidean-3}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_10070

open scoped RealInnerProductSpace

/-! ### Single-Location and Two-Location Euclidean Equilibrium -/

/-- If all red points coincide at a single location, then every Euclidean matching is balanced. -/
theorem isBalancedMatching_dist_of_subsingleton_red {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (ha : (Set.range a).Subsingleton) :
    IsBalancedMatching dist a b := by
  rw [isBalancedMatching_iff_forall_redDiffFun_const]
  intro i k
  refine ⟨0, fun j ↦ ?_⟩
  rw [redDiffFun_apply, ha ⟨i, rfl⟩ ⟨k, rfl⟩, sub_self]

/-- If all blue points coincide at a single location, then every Euclidean matching is balanced. -/
theorem isBalancedMatching_dist_of_subsingleton_blue {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hb : (Set.range b).Subsingleton) :
    IsBalancedMatching dist a b := by
  rw [isBalancedMatching_iff_forall_blueDiffFun_const]
  intro j l
  refine ⟨0, fun i ↦ ?_⟩
  rw [blueDiffFun_apply, hb ⟨j, rfl⟩ ⟨l, rfl⟩, sub_self]

/-- If the red point locations are `{p, q}`, then a Euclidean matching is balanced if and only if
all blue points lie on a common level set `dist p x - dist q x = lam`. -/
theorem isBalancedMatching_dist_iff_blue_mem_levelSet_of_two_red {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} {p q : EuclideanSpace ℝ (Fin 2)}
    (hR : Set.range a = {p, q}) :
    IsBalancedMatching dist a b ↔
      ∃ lam : ℝ, ∀ j : Fin n,
        b j ∈ {x : EuclideanSpace ℝ (Fin 2) | dist p x - dist q x = lam} := by
  rw [isBalancedMatching_iff_forall_redDiffFun_const]
  constructor
  · intro h
    have hp : p ∈ Set.range a := by rw [hR]; exact Set.mem_insert p {q}
    have hq : q ∈ Set.range a := by rw [hR]; exact Set.mem_insert_of_mem p rfl
    obtain ⟨i, hi⟩ := hp
    obtain ⟨k, hk⟩ := hq
    obtain ⟨lam, hlam⟩ := h i k
    refine ⟨lam, fun j ↦ ?_⟩
    change dist p (b j) - dist q (b j) = lam
    simpa only [redDiffFun_apply, hi, hk] using hlam j
  · rintro ⟨lam, hlam⟩ i k
    have hai : a i = p ∨ a i = q := by
      have hmem : a i ∈ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by rw [← hR]; exact ⟨i, rfl⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    have hak : a k = p ∨ a k = q := by
      have hmem : a k ∈ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by rw [← hR]; exact ⟨k, rfl⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    rcases hai with hai | hai <;> rcases hak with hak | hak
    · exact ⟨0, fun j ↦ by rw [redDiffFun_apply, hai, hak, sub_self]⟩
    · refine ⟨lam, fun j ↦ ?_⟩
      simpa only [redDiffFun_apply, hai, hak, Set.mem_ofPred_eq] using hlam j
    · refine ⟨-lam, fun j ↦ ?_⟩
      have hj : dist p (b j) - dist q (b j) = lam := by
        simpa only [Set.mem_ofPred_eq] using hlam j
      rw [redDiffFun_apply, hai, hak]
      linarith
    · exact ⟨0, fun j ↦ by rw [redDiffFun_apply, hai, hak, sub_self]⟩

/-- If the blue point locations are `{p', q'}`, then a Euclidean matching is balanced if and only
if all red points lie on a common level set `dist x p' - dist x q' = mu`. -/
theorem isBalancedMatching_dist_iff_red_mem_levelSet_of_two_blue {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} {p' q' : EuclideanSpace ℝ (Fin 2)}
    (hB : Set.range b = {p', q'}) :
    IsBalancedMatching dist a b ↔
      ∃ mu : ℝ, ∀ i : Fin n,
        a i ∈ {x : EuclideanSpace ℝ (Fin 2) | dist x p' - dist x q' = mu} := by
  rw [isBalancedMatching_iff_forall_blueDiffFun_const]
  constructor
  · intro h
    have hp' : p' ∈ Set.range b := by rw [hB]; exact Set.mem_insert p' {q'}
    have hq' : q' ∈ Set.range b := by rw [hB]; exact Set.mem_insert_of_mem p' rfl
    obtain ⟨j, hj⟩ := hp'
    obtain ⟨l, hl⟩ := hq'
    obtain ⟨mu, hmu⟩ := h j l
    refine ⟨mu, fun i ↦ ?_⟩
    change dist (a i) p' - dist (a i) q' = mu
    simpa only [blueDiffFun_apply, hj, hl] using hmu i
  · rintro ⟨mu, hmu⟩ j l
    have hbj : b j = p' ∨ b j = q' := by
      have hmem : b j ∈ ({p', q'} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [← hB]; exact ⟨j, rfl⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    have hbl : b l = p' ∨ b l = q' := by
      have hmem : b l ∈ ({p', q'} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [← hB]; exact ⟨l, rfl⟩
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
    rcases hbj with hbj | hbj <;> rcases hbl with hbl | hbl
    · exact ⟨0, fun i ↦ by rw [blueDiffFun_apply, hbj, hbl, sub_self]⟩
    · refine ⟨mu, fun i ↦ ?_⟩
      simpa only [blueDiffFun_apply, hbj, hbl, Set.mem_ofPred_eq] using hmu i
    · refine ⟨-mu, fun i ↦ ?_⟩
      have hi : dist (a i) p' - dist (a i) q' = mu := by
        simpa only [Set.mem_ofPred_eq] using hmu i
      rw [blueDiffFun_apply, hbj, hbl]
      linarith
    · exact ⟨0, fun i ↦ by rw [blueDiffFun_apply, hbj, hbl, sub_self]⟩

/-! ### Collinearity, Line Coincidence, and Linear Separation for Three or More Locations -/

private lemma isBalancedMatching_dist_symm {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hM : IsBalancedMatching dist a b) :
    IsBalancedMatching dist b a := by
  rw [isBalancedMatching_iff_distMatrix_rect] at hM ⊢
  intro i k j l
  have h := hM j l i k
  simp only [distMatrix_apply] at h ⊢
  rw [dist_comm (b i) (a j), dist_comm (b k) (a l), dist_comm (b i) (a l), dist_comm (b k) (a j)]
  linarith

private lemma exists_three_not_collinear_of_not_collinear {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬Collinear ℝ s) :
    ∃ p ∈ s, ∃ q ∈ s, ∃ r ∈ s,
      ¬Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    exact hnc (collinear_empty ℝ _)
  obtain ⟨p, hp⟩ := hne
  have h_not : ¬∃ v : EuclideanSpace ℝ (Fin 2), ∀ x ∈ s, ∃ t : ℝ, x = t • v +ᵥ p := by
    rwa [← collinear_iff_of_mem hp]
  have hq_ex : ∃ q ∈ s, q ≠ p := by
    by_contra h
    push Not at h
    exact h_not ⟨0, fun x hx ↦ ⟨0, by simp [h x hx]⟩⟩
  obtain ⟨q, hq, hqp⟩ := hq_ex
  have hr_ex : ∃ r ∈ s, ¬∃ t : ℝ, r = t • (q -ᵥ p) +ᵥ p := by
    by_contra h
    push Not at h
    exact h_not ⟨q -ᵥ p, h⟩
  obtain ⟨r, hr, hr_not⟩ := hr_ex
  refine ⟨p, hp, q, hq, r, hr, fun hcol ↦ ?_⟩
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set _))).mp hcol
  obtain ⟨tq, htq⟩ := hv q (by simp)
  obtain ⟨tr, htr⟩ := hv r (by simp)
  have htq_ne : tq ≠ 0 := by
    intro h0
    apply hqp
    rw [htq, h0, zero_smul, zero_vadd]
  refine hr_not ⟨tr / tq, ?_⟩
  have hv_q : q -ᵥ p = tq • v := by rw [htq, vadd_vsub]
  rw [hv_q, smul_smul, div_mul_cancel₀ _ htq_ne, ← htr]

private lemma collinear_red_of_isBalancedMatching_dist {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hM : IsBalancedMatching dist a b)
    (hb : 3 ≤ (Set.range b).ncard) : Collinear ℝ (Set.range a) := by
  by_contra hnc
  obtain ⟨p, hp, q, hq, r, hr, hnc3⟩ := exists_three_not_collinear_of_not_collinear hnc
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨m, rfl⟩ := hr
  obtain ⟨lam, hlam⟩ := (isBalancedMatching_iff_forall_redDiffFun_const dist a b).mp hM i k
  obtain ⟨mu, hmu⟩ := (isBalancedMatching_iff_forall_redDiffFun_const dist a b).mp hM i m
  have hsub : Set.range b ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        dist (a i) x - dist (a k) x = lam ∧ dist (a i) x - dist (a m) x = mu} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨by simpa only [redDiffFun_apply] using hlam j,
      by simpa only [redDiffFun_apply] using hmu j⟩
  have hle : (Set.range b).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub (finite_inter_dist_diff_levelSet hnc3 lam mu)).trans
      (ncard_inter_dist_diff_levelSet_le_two hnc3 lam mu)
  omega

private lemma finrank_direction_affineSpan_eq_one_of_collinear_of_three_le {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hcol : Collinear ℝ (Set.range p))
    (hp : 3 ≤ (Set.range p).ncard) :
    Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction = 1 := by
  have hle : Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction ≤ 1 := by
    rw [direction_affineSpan, ← collinear_iff_finrank_le_one]
    exact hcol
  obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff (Set.finite_range p)).mp (by omega)
  have hmem : x -ᵥ y ∈ (affineSpan ℝ (Set.range p)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hx hy
  have hne : x -ᵥ y ≠ 0 := vsub_ne_zero.mpr hxy
  have hnt_dir : Nontrivial (affineSpan ℝ (Set.range p)).direction :=
    ⟨⟨⟨x -ᵥ y, hmem⟩, 0, fun heq ↦ hne (congrArg Subtype.val heq)⟩⟩
  have hpos : 0 < Module.finrank ℝ (affineSpan ℝ (Set.range p)).direction :=
    (Module.finrank_pos_iff_of_free ℝ _).mpr hnt_dir
  omega

private lemma exists_three_distinct_indices_of_three_le {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} (hp : 3 ≤ (Set.range p).ncard) :
    ∃ j : Fin 3 → Fin n, Function.Injective (p ∘ j) := by
  have hfin : (Set.range p).Finite := Set.finite_range p
  have henc : (3 : ℕ∞) ≤ (Set.range p).encard := by
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast hp
  obtain ⟨f, hf, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective (Set.range p) 3).mp henc
  choose j hj using hf
  refine ⟨j, fun u v huv ↦ hfinj ?_⟩
  rw [← hj u, ← hj v]
  exact huv

private lemma affineSpan_red_eq_affineSpan_blue {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)} (hM : IsBalancedMatching dist a b)
    (ha : 3 ≤ (Set.range a).ncard) (hb : 3 ≤ (Set.range b).ncard)
    (hca : Collinear ℝ (Set.range a)) (hcb : Collinear ℝ (Set.range b)) :
    affineSpan ℝ (Set.range a) = affineSpan ℝ (Set.range b) := by
  set LR := affineSpan ℝ (Set.range a)
  set LB := affineSpan ℝ (Set.range b)
  have hLR_dim : Module.finrank ℝ LR.direction = 1 :=
    finrank_direction_affineSpan_eq_one_of_collinear_of_three_le hca ha
  have hLB_dim : Module.finrank ℝ LB.direction = 1 :=
    finrank_direction_affineSpan_eq_one_of_collinear_of_three_le hcb hb
  by_contra hne
  have ha_ne : (Set.range a).Nonempty := (Set.ncard_pos (Set.finite_range a)).mp (by omega)
  obtain ⟨_, i₀, rfl⟩ := ha_ne
  have ha₀_LR : a i₀ ∈ LR := mem_affineSpan ℝ ⟨i₀, rfl⟩
  have hperp_of_ne : ∀ u v : Fin n, b u ≠ b v →
      LR = AffineSubspace.perpBisector (b u) (b v) := by
    intro u v huv
    obtain ⟨lam, hlam⟩ := (isBalancedMatching_iff_forall_blueDiffFun_const dist a b).mp hM u v
    have htri := line_inter_dist_diff_levelSet_trichotomy huv hLR_dim
      (subset_affineSpan ℝ (Set.range a))
      (by rintro _ ⟨i, rfl⟩; simpa only [Set.mem_ofPred_eq, blueDiffFun_apply] using hlam i) ha
    rcases htri with ⟨_, hpb⟩ | ⟨_, hspan, _⟩
    · exact hpb
    · exfalso
      apply hne
      have hLR_le_LB : LR ≤ LB := by
        rw [hspan, affineSpan_le]
        intro x hx
        rcases hx with rfl | rfl
        · exact mem_affineSpan ℝ ⟨u, rfl⟩
        · exact mem_affineSpan ℝ ⟨v, rfl⟩
      have hdir_eq : LR.direction = LB.direction :=
        Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hLR_le_LB)
          (hLR_dim.trans hLB_dim.symm)
      exact (AffineSubspace.eq_iff_direction_eq_of_mem ha₀_LR (hLR_le_LB ha₀_LR)).mpr hdir_eq
  obtain ⟨j, hj_inj⟩ := exists_three_distinct_indices_of_three_le hb
  set b₀ := b (j 0)
  set b₁ := b (j 1)
  set b₂ := b (j 2)
  have hb₀₁ : b₀ ≠ b₁ := hj_inj.ne (by decide)
  have hb₀₂ : b₀ ≠ b₂ := hj_inj.ne (by decide)
  have hb₁₂ : b₁ ≠ b₂ := hj_inj.ne (by decide)
  have hLR_pb01 : LR = AffineSubspace.perpBisector b₀ b₁ := hperp_of_ne (j 0) (j 1) hb₀₁
  have hLR_pb02 : LR = AffineSubspace.perpBisector b₀ b₂ := hperp_of_ne (j 0) (j 2) hb₀₂
  have hm₁_LR : midpoint ℝ b₀ b₁ ∈ LR := by
    rw [hLR_pb01]
    exact AffineSubspace.midpoint_mem_perpBisector b₀ b₁
  have hm₂_LR : midpoint ℝ b₀ b₂ ∈ LR := by
    rw [hLR_pb02]
    exact AffineSubspace.midpoint_mem_perpBisector b₀ b₂
  have hmdiff_dir : midpoint ℝ b₀ b₂ -ᵥ midpoint ℝ b₀ b₁ ∈ LR.direction :=
    AffineSubspace.vsub_mem_direction hm₂_LR hm₁_LR
  rw [hLR_pb01, AffineSubspace.direction_perpBisector] at hmdiff_dir
  have hinner_m : ⟪midpoint ℝ b₀ b₂ - midpoint ℝ b₀ b₁, b₁ - b₀⟫ = 0 := by
    have hmem : b₁ - b₀ ∈ ℝ ∙ (b₁ -ᵥ b₀) := Submodule.subset_span rfl
    rw [real_inner_comm]
    exact hmdiff_dir (b₁ - b₀) hmem
  have hmid_eq : midpoint ℝ b₀ b₂ - midpoint ℝ b₀ b₁ = (2 : ℝ)⁻¹ • (b₂ - b₁) := by
    rw [midpoint_eq_smul_add, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hinner_b : ⟪b₂ - b₁, b₁ - b₀⟫ = 0 := by
    rw [hmid_eq, real_inner_smul_left] at hinner_m
    exact (mul_eq_zero.mp hinner_m).resolve_left (by norm_num)
  have hb₁₀_dir : b₁ - b₀ ∈ LB.direction :=
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ ⟨j 1, rfl⟩) (mem_affineSpan ℝ ⟨j 0, rfl⟩)
  have hb₂₁_dir : b₂ - b₁ ∈ LB.direction :=
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ ⟨j 2, rfl⟩) (mem_affineSpan ℝ ⟨j 1, rfl⟩)
  have hb₁₀_ne : b₁ - b₀ ≠ 0 := sub_ne_zero.mpr hb₀₁.symm
  have hLB_span : LB.direction = ℝ ∙ (b₁ - b₀) :=
    eq_span_singleton_of_mem_of_finrank_eq_one hLB_dim hb₁₀_dir hb₁₀_ne
  rw [hLB_span, Submodule.mem_span_singleton] at hb₂₁_dir
  obtain ⟨c, hc⟩ := hb₂₁_dir
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hb₁₂
    have hsub : b₂ - b₁ = 0 := by rw [← hc, hc0, zero_smul]
    exact (sub_eq_zero.mp hsub).symm
  rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_eq_zero] at hinner_b
  rcases hinner_b with rfl | hnorm
  · exact hc_ne rfl
  · exact hb₁₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private lemma exists_unit_dir_of_finrank_one
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (hL : Module.finrank ℝ L.direction = 1) :
    ∃ e : EuclideanSpace ℝ (Fin 2),
      e ∈ L.direction ∧ ‖e‖ = 1 ∧ ⟪e, e⟫ = 1 ∧ L.direction = ℝ ∙ e := by
  have hdir_ne : L.direction ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hL
    omega
  obtain ⟨e₀, he₀_mem, he₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
  set e : EuclideanSpace ℝ (Fin 2) := ‖e₀‖⁻¹ • e₀
  have he_mem : e ∈ L.direction := L.direction.smul_mem _ he₀_mem
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm he₀_ne
  have he_inner : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have he_ne : e ≠ 0 := fun h0 ↦ by simp [h0] at he_norm
  have hspan : L.direction = ℝ ∙ e := eq_span_singleton_of_mem_of_finrank_eq_one hL he_mem he_ne
  exact ⟨e, he_mem, he_norm, he_inner, hspan⟩

private lemma exists_canonical_affineCoord
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) [Nonempty L]
    (hL : Module.finrank ℝ L.direction = 1) :
    ∃ t : L →ᵃ[ℝ] ℝ, Function.Injective t ∧
      ∀ x y : L, dist (x : EuclideanSpace ℝ (Fin 2)) y = |t x - t y| := by
  obtain ⟨e, _, he_norm, he_inner, hspan⟩ := exists_unit_dir_of_finrank_one L hL
  let p₀ : L := Classical.arbitrary L
  let lin : L.direction →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪(v : EuclideanSpace ℝ (Fin 2)), e⟫
      map_add' := fun u v ↦ by simp only [Submodule.coe_add, inner_add_left]
      map_smul' := fun r v ↦ by
        simp only [SetLike.val_smul, real_inner_smul_left, RingHom.id_apply, smul_eq_mul] }
  let t : L →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ ⟪(x : EuclideanSpace ℝ (Fin 2)) - p₀, e⟫
      linear := lin
      map_vadd' := fun x v ↦ by
        simp only [AffineSubspace.coe_vadd, vadd_eq_add, lin, LinearMap.coe_mk, AddHom.coe_mk]
        have hsub : (v : EuclideanSpace ℝ (Fin 2)) + (x : EuclideanSpace ℝ (Fin 2)) - p₀ =
            (v : EuclideanSpace ℝ (Fin 2)) + ((x : EuclideanSpace ℝ (Fin 2)) - p₀) := by abel
        rw [hsub, inner_add_left] }
  have hdiff : ∀ x y : L,
      (x : EuclideanSpace ℝ (Fin 2)) - y = (t x - t y) • e := by
    intro x y
    have hmem : (x : EuclideanSpace ℝ (Fin 2)) - y ∈ L.direction :=
      AffineSubspace.vsub_mem_direction x.2 y.2
    rw [hspan, Submodule.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    have htxy : t x - t y = r := by
      have h1 : (x : EuclideanSpace ℝ (Fin 2)) - p₀ - (y - p₀) = r • e := by
        calc (x : EuclideanSpace ℝ (Fin 2)) - p₀ - (y - p₀)
            = (x : EuclideanSpace ℝ (Fin 2)) - y := by abel
          _ = r • e := hr.symm
      change ⟪(x : EuclideanSpace ℝ (Fin 2)) - p₀, e⟫ -
        ⟪(y : EuclideanSpace ℝ (Fin 2)) - p₀, e⟫ = r
      rw [← inner_sub_left, h1, real_inner_smul_left, he_inner, mul_one]
    rw [htxy, hr]
  refine ⟨t, fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · apply Subtype.ext
    have h0 : (x : EuclideanSpace ℝ (Fin 2)) - y = 0 := by
      rw [hdiff x y, hxy, sub_self, zero_smul]
    exact sub_eq_zero.mp h0
  · rw [dist_eq_norm, hdiff x y, norm_smul, Real.norm_eq_abs, he_norm, mul_one]

private lemma affineCoord_props_of_injective
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) [Nonempty L]
    (hL : Module.finrank ℝ L.direction = 1) (t : L →ᵃ[ℝ] ℝ) (ht : Function.Injective t) :
    ∃ (c : ℝ) (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (h : L ≃ₜ ℝ),
      0 < c ∧
      (∀ x y : L, dist (x : EuclideanSpace ℝ (Fin 2)) y = c * |t x - t y|) ∧
      (∀ x : L, φ x = t x) ∧
      (∀ x : L, h x = t x) := by
  obtain ⟨e, he_mem, he_norm, he_inner, hspan⟩ := exists_unit_dir_of_finrank_one L hL
  let p₀ : L := Classical.arbitrary L
  let eL : L.direction := ⟨e, he_mem⟩
  let k : ℝ := t.linear eL
  have hk : k ≠ 0 := by
    intro hk0
    let p₁ : L := eL +ᵥ p₀
    have hp₁ : t p₁ = t p₀ := by
      dsimp only [p₁]
      rw [t.map_vadd]
      change k + t p₀ = t p₀
      rw [hk0, zero_add]
    have hpeq : p₁ = p₀ := ht hp₁
    have hveq : (eL : EuclideanSpace ℝ (Fin 2)) + p₀ = p₀ :=
      congrArg Subtype.val hpeq
    have he0 : e = 0 := add_eq_right.mp hveq
    rw [he0, norm_zero] at he_norm
    exact zero_ne_one he_norm
  have hxy_repr : ∀ x y : L, ∃ r : ℝ,
      x -ᵥ y = r • eL ∧ t x - t y = r * k ∧
        dist (x : EuclideanSpace ℝ (Fin 2)) y = |r| := by
    intro x y
    have hmem : (x : EuclideanSpace ℝ (Fin 2)) - y ∈ L.direction :=
      AffineSubspace.vsub_mem_direction x.2 y.2
    rw [hspan, Submodule.mem_span_singleton] at hmem
    obtain ⟨r, hr⟩ := hmem
    have hvsub : x -ᵥ y = r • eL := by
      apply Subtype.ext
      simpa only [AffineSubspace.coe_vsub, vsub_eq_sub, SetLike.val_smul, eL] using hr.symm
    have hlin : t x - t y = r * k := by
      change t x -ᵥ t y = r * k
      rw [← AffineMap.linear_apply_vsub, hvsub, LinearMap.map_smul, smul_eq_mul]
    have hdist : dist (x : EuclideanSpace ℝ (Fin 2)) y = |r| := by
      rw [dist_eq_norm, ← hr, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
    exact ⟨r, hvsub, hlin, hdist⟩
  let φlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ k * ⟪v, e⟫
      map_add' := fun u v ↦ by rw [inner_add_left, mul_add]
      map_smul' := fun r v ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
        ring }
  let φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    { toFun := fun v ↦ t p₀ + k * ⟪v - p₀, e⟫
      linear := φlin
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, φlin, LinearMap.coe_mk, AddHom.coe_mk]
        have hsub : v + p - p₀ = v + (p - p₀) := by abel
        rw [hsub, inner_add_left]
        ring }
  have hφ_eq : ∀ x : L, φ x = t x := by
    intro x
    obtain ⟨r, hxsub, htx, _⟩ := hxy_repr x p₀
    have hx_diff : (x : EuclideanSpace ℝ (Fin 2)) - p₀ = r • e := by
      have := congrArg Subtype.val hxsub
      simpa only [AffineSubspace.coe_vsub, vsub_eq_sub, SetLike.val_smul, eL] using this
    simp only [φ, AffineMap.coe_mk]
    rw [hx_diff, real_inner_smul_left, he_inner, mul_one]
    linarith
  let invFun : ℝ → L := fun s ↦
    ⟨(p₀ : EuclideanSpace ℝ (Fin 2)) + ((s - t p₀) / k) • e, by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (L.direction.smul_mem _ he_mem) p₀.2⟩
  have hcont_to : Continuous (fun x : L ↦ t x) := by
    have hfun : (fun x : L ↦ t x) =
        fun x : L ↦ t p₀ + k * ⟪(x : EuclideanSpace ℝ (Fin 2)) - p₀, e⟫ :=
      funext fun x ↦ (hφ_eq x).symm
    rw [hfun]
    exact continuous_const.add
      (continuous_const.mul ((continuous_subtype_val.sub continuous_const).inner continuous_const))
  have hcont_inv : Continuous invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add
      (((continuous_id.sub continuous_const).div_const k).smul continuous_const)
  let h : L ≃ₜ ℝ :=
    { toFun := fun x ↦ t x
      invFun := invFun
      left_inv := fun x ↦ by
        apply ht
        obtain ⟨r, hxsub, htx, _⟩ := hxy_repr x p₀
        have hx_val : t x = t p₀ + r * k := by linarith
        dsimp only [invFun]
        rw [← hφ_eq]
        simp only [φ, AffineMap.coe_mk]
        have hsub : (p₀ : EuclideanSpace ℝ (Fin 2)) + ((t x - t p₀) / k) • e - p₀ =
            ((t x - t p₀) / k) • e := by abel
        rw [hsub, real_inner_smul_left, he_inner, mul_one, mul_div_cancel₀ _ hk]
        ring
      right_inv := fun s ↦ by
        dsimp only [invFun]
        rw [← hφ_eq]
        simp only [φ, AffineMap.coe_mk]
        have hsub : (p₀ : EuclideanSpace ℝ (Fin 2)) + ((s - t p₀) / k) • e - p₀ =
            ((s - t p₀) / k) • e := by abel
        rw [hsub, real_inner_smul_left, he_inner, mul_one, mul_div_cancel₀ _ hk]
        ring
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }
  refine ⟨|k|⁻¹, φ, h, inv_pos.mpr (abs_pos.mpr hk), fun x y ↦ ?_, hφ_eq, fun _ ↦ rfl⟩
  obtain ⟨r, _, htxy, hdist⟩ := hxy_repr x y
  rw [hdist, htxy, abs_mul, mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hk), mul_one]

/-- When both color classes contain at least three distinct points, a Euclidean matching is
balanced if and only if all red and blue points lie on a common line and are linearly separated
along it. -/
theorem isBalancedMatching_dist_iff_collinear_linearlySeparated {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)}
    (ha : 3 ≤ (Set.range a).ncard) (hb : 3 ≤ (Set.range b).ncard) :
    IsBalancedMatching dist a b ↔
      ∃ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (_ : Nonempty L)
        (t : L →ᵃ[ℝ] ℝ) (haL : ∀ i : Fin n, a i ∈ L) (hbL : ∀ j : Fin n, b j ∈ L),
        Module.finrank ℝ L.direction = 1 ∧ Function.Injective t ∧
          ((∀ i j : Fin n, t ⟨a i, haL i⟩ ≤ t ⟨b j, hbL j⟩) ∨
            (∀ i j : Fin n, t ⟨b j, hbL j⟩ ≤ t ⟨a i, haL i⟩)) := by
  constructor
  · intro hM
    have hca : Collinear ℝ (Set.range a) := collinear_red_of_isBalancedMatching_dist hM hb
    have hcb : Collinear ℝ (Set.range b) :=
      collinear_red_of_isBalancedMatching_dist (isBalancedMatching_dist_symm hM) ha
    have hspan_eq : affineSpan ℝ (Set.range a) = affineSpan ℝ (Set.range b) :=
      affineSpan_red_eq_affineSpan_blue hM ha hb hca hcb
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := affineSpan ℝ (Set.range a)
    have haL : ∀ i : Fin n, a i ∈ L := fun i ↦ mem_affineSpan ℝ ⟨i, rfl⟩
    have hbL : ∀ j : Fin n, b j ∈ L := fun j ↦ by
      dsimp only [L]
      rw [hspan_eq]
      exact mem_affineSpan ℝ ⟨j, rfl⟩
    have hn_pos : 0 < n := by
      have ha_ne : (Set.range a).Nonempty := (Set.ncard_pos (Set.finite_range a)).mp (by omega)
      obtain ⟨_, i₀, _⟩ := ha_ne
      exact i₀.pos
    have hL_ne : Nonempty L := ⟨⟨a ⟨0, hn_pos⟩, haL ⟨0, hn_pos⟩⟩⟩
    have hL_dim : Module.finrank ℝ L.direction = 1 :=
      finrank_direction_affineSpan_eq_one_of_collinear_of_three_le hca ha
    obtain ⟨t, ht_inj, hdist_t⟩ := exists_canonical_affineCoord L hL_dim
    obtain ⟨u, _, hu_min⟩ := Finset.exists_min_image Finset.univ
      (fun j : Fin n ↦ t ⟨b j, hbL j⟩) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin n ↦ t ⟨b j, hbL j⟩) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    set tu := t ⟨b u, hbL u⟩
    set tv := t ⟨b v, hbL v⟩
    have htuv : tu < tv := by
      obtain ⟨_, _, ⟨j₁, rfl⟩, ⟨j₂, rfl⟩, hj₁₂⟩ :=
        (Set.one_lt_ncard_iff (Set.finite_range b)).mp (by omega)
      have hne_t : t ⟨b j₁, hbL j₁⟩ ≠ t ⟨b j₂, hbL j₂⟩ := fun heq ↦
        hj₁₂ (congrArg Subtype.val (ht_inj heq))
      have h₁_le : tu ≤ t ⟨b j₁, hbL j₁⟩ := hu_min j₁ (Finset.mem_univ j₁)
      have h₁_ge : t ⟨b j₁, hbL j₁⟩ ≤ tv := hv_max j₁ (Finset.mem_univ j₁)
      have h₂_le : tu ≤ t ⟨b j₂, hbL j₂⟩ := hu_min j₂ (Finset.mem_univ j₂)
      have h₂_ge : t ⟨b j₂, hbL j₂⟩ ≤ tv := hv_max j₂ (Finset.mem_univ j₂)
      rcases lt_or_gt_of_ne hne_t with hlt | hgt <;> linarith
    obtain ⟨mu, hmu⟩ := (isBalancedMatching_iff_forall_blueDiffFun_const dist a b).mp hM u v
    have hmu_eq : ∀ i : Fin n,
        |t ⟨a i, haL i⟩ - tu| - |t ⟨a i, haL i⟩ - tv| = mu := by
      intro i
      have h1 := hdist_t ⟨a i, haL i⟩ ⟨b u, hbL u⟩
      have h2 := hdist_t ⟨a i, haL i⟩ ⟨b v, hbL v⟩
      have hi := hmu i
      simp only [blueDiffFun_apply] at hi
      change dist (a i) (b u) = |t ⟨a i, haL i⟩ - tu| at h1
      change dist (a i) (b v) = |t ⟨a i, haL i⟩ - tv| at h2
      linarith
    refine ⟨L, hL_ne, t, haL, hbL, hL_dim, ht_inj, ?_⟩
    by_cases hleft : mu = tu - tv
    · refine Or.inl fun i j ↦ ?_
      have hi := hmu_eq i
      rw [hleft] at hi
      have hle_u : t ⟨a i, haL i⟩ ≤ tu := by
        by_contra hgt
        push Not at hgt
        rw [abs_of_pos (sub_pos.mpr hgt)] at hi
        rcases le_or_gt tv (t ⟨a i, haL i⟩) with hge | hlt
        · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hi
          linarith
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hi
          linarith
      exact hle_u.trans (hu_min j (Finset.mem_univ j))
    · by_cases hright : mu = tv - tu
      · refine Or.inr fun i j ↦ ?_
        have hi := hmu_eq i
        rw [hright] at hi
        have hge_v : tv ≤ t ⟨a i, haL i⟩ := by
          by_contra hlt
          push Not at hlt
          rw [abs_of_neg (sub_neg.mpr hlt)] at hi
          rcases le_or_gt (t ⟨a i, haL i⟩) tu with hle | hgt
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hi
            linarith
          · rw [abs_of_pos (sub_pos.mpr hgt)] at hi
            linarith
        exact (hv_max j (Finset.mem_univ j)).trans hge_v
      · exfalso
        have ha_const : ∀ i : Fin n, t ⟨a i, haL i⟩ = (mu + tu + tv) / 2 := by
          intro i
          have hi := hmu_eq i
          rcases le_or_gt (t ⟨a i, haL i⟩) tu with hle | hgt
          · exfalso
            apply hleft
            have hlt_v : t ⟨a i, haL i⟩ < tv := hle.trans_lt htuv
            rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_neg (sub_neg.mpr hlt_v)] at hi
            linarith
          · rcases le_or_gt tv (t ⟨a i, haL i⟩) with hge | hlt
            · exfalso
              apply hright
              rw [abs_of_pos (sub_pos.mpr hgt), abs_of_nonneg (sub_nonneg.mpr hge)] at hi
              linarith
            · rw [abs_of_pos (sub_pos.mpr hgt), abs_of_neg (sub_neg.mpr hlt)] at hi
              linarith
        have ha_sub : (Set.range a).Subsingleton := by
          rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩
          exact congrArg Subtype.val (ht_inj ((ha_const i).trans (ha_const k).symm))
        have ha_le1 : (Set.range a).ncard ≤ 1 :=
          (Set.ncard_le_one (Set.finite_range a)).mpr (fun x hx y hy ↦ ha_sub hx hy)
        omega
  · rintro ⟨L, hL_ne, t, haL, hbL, hL_dim, ht_inj, hsep⟩
    obtain ⟨c, _, _, _, hdist_t, _, _⟩ := affineCoord_props_of_injective L hL_dim t ht_inj
    rw [isBalancedMatching_iff_additive]
    rcases hsep with hle | hge
    · refine ⟨fun i ↦ -c * t ⟨a i, haL i⟩, fun j ↦ c * t ⟨b j, hbL j⟩, fun i j ↦ ?_⟩
      rw [distMatrix_apply, hdist_t ⟨a i, haL i⟩ ⟨b j, hbL j⟩,
        abs_of_nonpos (sub_nonpos.mpr (hle i j))]
      ring
    · refine ⟨fun i ↦ c * t ⟨a i, haL i⟩, fun j ↦ -c * t ⟨b j, hbL j⟩, fun i j ↦ ?_⟩
      rw [distMatrix_apply, hdist_t ⟨a i, haL i⟩ ⟨b j, hbL j⟩,
        abs_of_nonneg (sub_nonneg.mpr (hge i j))]
      ring

private lemma preimage_convexHull_eq_preimage_Icc
    {n : ℕ} (hn : 0 < n) (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (hL : L ≃ₜ ℝ)
    (hφ : ∀ x : L, φ x = hL x)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hpL : ∀ i : Fin n, p i ∈ L) :
    let f : Fin n → ℝ := fun i ↦ hL ⟨p i, hpL i⟩
    let m := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
    let M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
    (Subtype.val : L → EuclideanSpace ℝ (Fin 2)) ⁻¹' convexHull ℝ (Set.range p) =
      hL ⁻¹' Set.Icc m M := by
  intro f m M
  have hsub_L : convexHull ℝ (Set.range p) ⊆ (L : Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_min (by rintro _ ⟨i, rfl⟩; exact hpL i) L.convex
  have himg : φ '' convexHull ℝ (Set.range p) = convexHull ℝ (Set.range f) := by
    rw [AffineMap.image_convexHull]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_range, f]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hφ ⟨p i, hpL i⟩).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨p i, ⟨i, rfl⟩, hφ ⟨p i, hpL i⟩⟩
  have hhull_Icc : convexHull ℝ (Set.range f) = Set.Icc m M := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_Icc m M)
      rintro _ ⟨i, rfl⟩
      exact ⟨Finset.inf'_le f (Finset.mem_univ i), Finset.le_sup' f (Finset.mem_univ i)⟩
    · obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
      obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
      have hm_mem : m ∈ convexHull ℝ (Set.range f) :=
        subset_convexHull ℝ (Set.range f) ⟨im, him.symm⟩
      have hM_mem : M ∈ convexHull ℝ (Set.range f) :=
        subset_convexHull ℝ (Set.range f) ⟨iM, hiM.symm⟩
      have hmM : m ≤ M := by
        dsimp only [m, M]
        rw [him]
        exact Finset.le_sup' f (Finset.mem_univ im)
      rw [← segment_eq_Icc hmM]
      exact (convex_convexHull ℝ (Set.range f)).segment_subset hm_mem hM_mem
  ext x
  simp only [Set.mem_preimage]
  constructor
  · intro hx
    rw [← hhull_Icc, ← himg]
    exact ⟨x, hx, hφ x⟩
  · intro hx
    rw [← hhull_Icc, ← himg] at hx
    obtain ⟨y, hy, hy_eq⟩ := hx
    have hyL : y ∈ L := hsub_L hy
    have hxy : x = ⟨y, hyL⟩ := hL.injective (hy_eq.symm.trans (hφ ⟨y, hyL⟩))
    have hxy_val : (x : EuclideanSpace ℝ (Fin 2)) = y := congrArg Subtype.val hxy
    rwa [hxy_val]

private lemma disjoint_convexHull_interiors_iff_linearlySeparated
    {n : ℕ} {a b : Fin n → EuclideanSpace ℝ (Fin 2)}
    (ha : 3 ≤ (Set.range a).ncard) (hb : 3 ≤ (Set.range b).ncard)
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) [Nonempty L]
    (hL_dim : Module.finrank ℝ L.direction = 1) (t : L →ᵃ[ℝ] ℝ) (ht_inj : Function.Injective t)
    (haL : ∀ i : Fin n, a i ∈ L) (hbL : ∀ j : Fin n, b j ∈ L) :
    Disjoint
      (interior ((Subtype.val : L → EuclideanSpace ℝ (Fin 2)) ⁻¹' convexHull ℝ (Set.range a)))
      (interior ((Subtype.val : L → EuclideanSpace ℝ (Fin 2)) ⁻¹' convexHull ℝ (Set.range b))) ↔
      (∀ i j : Fin n, t ⟨a i, haL i⟩ ≤ t ⟨b j, hbL j⟩) ∨
        (∀ i j : Fin n, t ⟨b j, hbL j⟩ ≤ t ⟨a i, haL i⟩) := by
  have hn : 0 < n := by
    have ha_ne : (Set.range a).Nonempty := (Set.ncard_pos (Set.finite_range a)).mp (by omega)
    obtain ⟨_, i₀, _⟩ := ha_ne
    exact i₀.pos
  obtain ⟨_, φ, h, _, _, hφ, hh⟩ := affineCoord_props_of_injective L hL_dim t ht_inj
  have hφh : ∀ x : L, φ x = h x := fun x ↦ (hφ x).trans (hh x).symm
  let fa : Fin n → ℝ := fun i ↦ h ⟨a i, haL i⟩
  let fb : Fin n → ℝ := fun j ↦ h ⟨b j, hbL j⟩
  let ma := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fa
  let Ma := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fa
  let mb := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fb
  let Mb := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fb
  have ha_pre :
      (Subtype.val : L → EuclideanSpace ℝ (Fin 2)) ⁻¹' convexHull ℝ (Set.range a) =
        h ⁻¹' Set.Icc ma Ma :=
    preimage_convexHull_eq_preimage_Icc hn L φ h hφh a haL
  have hb_pre :
      (Subtype.val : L → EuclideanSpace ℝ (Fin 2)) ⁻¹' convexHull ℝ (Set.range b) =
        h ⁻¹' Set.Icc mb Mb :=
    preimage_convexHull_eq_preimage_Icc hn L φ h hφh b hbL
  have hma_lt : ma < Ma := by
    obtain ⟨_, _, ⟨i₁, rfl⟩, ⟨i₂, rfl⟩, hi₁₂⟩ :=
      (Set.one_lt_ncard_iff (Set.finite_range a)).mp (by omega)
    have hne_f : fa i₁ ≠ fa i₂ := fun heq ↦ by
      apply hi₁₂
      exact congrArg Subtype.val (h.injective heq)
    have h₁_le : ma ≤ fa i₁ := Finset.inf'_le fa (Finset.mem_univ i₁)
    have h₁_ge : fa i₁ ≤ Ma := Finset.le_sup' fa (Finset.mem_univ i₁)
    have h₂_le : ma ≤ fa i₂ := Finset.inf'_le fa (Finset.mem_univ i₂)
    have h₂_ge : fa i₂ ≤ Ma := Finset.le_sup' fa (Finset.mem_univ i₂)
    rcases lt_or_gt_of_ne hne_f with hlt | hgt <;> linarith
  have hmb_lt : mb < Mb := by
    obtain ⟨_, _, ⟨j₁, rfl⟩, ⟨j₂, rfl⟩, hj₁₂⟩ :=
      (Set.one_lt_ncard_iff (Set.finite_range b)).mp (by omega)
    have hne_f : fb j₁ ≠ fb j₂ := fun heq ↦ by
      apply hj₁₂
      exact congrArg Subtype.val (h.injective heq)
    have h₁_le : mb ≤ fb j₁ := Finset.inf'_le fb (Finset.mem_univ j₁)
    have h₁_ge : fb j₁ ≤ Mb := Finset.le_sup' fb (Finset.mem_univ j₁)
    have h₂_le : mb ≤ fb j₂ := Finset.inf'_le fb (Finset.mem_univ j₂)
    have h₂_ge : fb j₂ ≤ Mb := Finset.le_sup' fb (Finset.mem_univ j₂)
    rcases lt_or_gt_of_ne hne_f with hlt | hgt <;> linarith
  rw [ha_pre, hb_pre, ← h.preimage_interior, ← h.preimage_interior, interior_Icc, interior_Icc]
  have hdisj_iff : Disjoint (h ⁻¹' Set.Ioo ma Ma) (h ⁻¹' Set.Ioo mb Mb) ↔
      Ma ≤ mb ∨ Mb ≤ ma := by
    constructor
    · intro hdisj
      by_contra hnot
      push Not at hnot
      obtain ⟨hmb_lt_Ma, hma_lt_Mb⟩ := hnot
      let mid : ℝ := (max ma mb + min Ma Mb) / 2
      have hmax_lt_min : max ma mb < min Ma Mb :=
        max_lt (lt_min hma_lt hma_lt_Mb) (lt_min hmb_lt_Ma hmb_lt)
      have hmid_a : mid ∈ Set.Ioo ma Ma :=
        ⟨(le_max_left ma mb).trans_lt (by dsimp only [mid]; linarith),
          (by dsimp only [mid]; linarith : mid < min Ma Mb).trans_le (min_le_left Ma Mb)⟩
      have hmid_b : mid ∈ Set.Ioo mb Mb :=
        ⟨(le_max_right ma mb).trans_lt (by dsimp only [mid]; linarith),
          (by dsimp only [mid]; linarith : mid < min Ma Mb).trans_le (min_le_right Ma Mb)⟩
      have hmem_a : h.symm mid ∈ h ⁻¹' Set.Ioo ma Ma := by
        simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hmid_a
      have hmem_b : h.symm mid ∈ h ⁻¹' Set.Ioo mb Mb := by
        simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hmid_b
      exact Set.disjoint_left.mp hdisj hmem_a hmem_b
    · rintro (hle | hge)
      · rw [Set.disjoint_left]
        intro x hxa hxb
        simp only [Set.mem_preimage, Set.mem_Ioo] at hxa hxb
        linarith
      · rw [Set.disjoint_left]
        intro x hxa hxb
        simp only [Set.mem_preimage, Set.mem_Ioo] at hxa hxb
        linarith
  rw [hdisj_iff]
  have hMa_le_mb : Ma ≤ mb ↔ ∀ i j : Fin n, t ⟨a i, haL i⟩ ≤ t ⟨b j, hbL j⟩ := by
    simp only [← hh]
    constructor
    · intro hle i j
      exact (Finset.le_sup' fa (Finset.mem_univ i)).trans
        (hle.trans (Finset.inf'_le fb (Finset.mem_univ j)))
    · intro hij
      obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fa
      obtain ⟨jm, _, hjm⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fb
      dsimp only [Ma, mb]
      rw [hiM, hjm]
      exact hij iM jm
  have hMb_le_ma : Mb ≤ ma ↔ ∀ i j : Fin n, t ⟨b j, hbL j⟩ ≤ t ⟨a i, haL i⟩ := by
    simp only [← hh]
    constructor
    · intro hle i j
      exact (Finset.le_sup' fb (Finset.mem_univ j)).trans
        (hle.trans (Finset.inf'_le fa (Finset.mem_univ i)))
    · intro hij
      obtain ⟨jM, _, hjM⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fb
      obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fa
      dsimp only [Mb, ma]
      rw [hjM, him]
      exact hij im jM
  rw [hMa_le_mb, hMb_le_ma]

/-- Equivalent convex-hull formulation of Euclidean equilibrium for three or more distinct points in
each color class: all red and blue points lie on a common line and the interiors of their convex
hulls within that line are disjoint. -/
theorem isBalancedMatching_dist_iff_collinear_disjoint_convexHull_interiors {n : ℕ}
    {a b : Fin n → EuclideanSpace ℝ (Fin 2)}
    (ha : 3 ≤ (Set.range a).ncard) (hb : 3 ≤ (Set.range b).ncard) :
    IsBalancedMatching dist a b ↔
      ∃ (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
        Module.finrank ℝ L.direction = 1 ∧
        (∀ i : Fin n, a i ∈ L) ∧ (∀ j : Fin n, b j ∈ L) ∧
        Disjoint
          (interior
            ((Subtype.val : L → EuclideanSpace ℝ (Fin 2)) ⁻¹' convexHull ℝ (Set.range a)))
          (interior
            ((Subtype.val : L → EuclideanSpace ℝ (Fin 2)) ⁻¹' convexHull ℝ (Set.range b))) := by
  rw [isBalancedMatching_dist_iff_collinear_linearlySeparated ha hb]
  constructor
  · rintro ⟨L, _, t, haL, hbL, hL_dim, ht_inj, hsep⟩
    refine ⟨L, hL_dim, haL, hbL, ?_⟩
    exact (disjoint_convexHull_interiors_iff_linearlySeparated ha hb L hL_dim t ht_inj haL hbL).mpr
      hsep
  · rintro ⟨L, hL_dim, haL, hbL, hdisj⟩
    have hn : 0 < n := by
      have ha_ne : (Set.range a).Nonempty := (Set.ncard_pos (Set.finite_range a)).mp (by omega)
      obtain ⟨_, i₀, _⟩ := ha_ne
      exact i₀.pos
    have hL_ne : Nonempty L := ⟨⟨a ⟨0, hn⟩, haL ⟨0, hn⟩⟩⟩
    obtain ⟨t, ht_inj, _⟩ := exists_canonical_affineCoord L hL_dim
    have hsep :=
      (disjoint_convexHull_interiors_iff_linearlySeparated ha hb L hL_dim t ht_inj haL hbL).mp
        hdisj
    exact ⟨L, hL_ne, t, haL, hbL, hL_dim, ht_inj, hsep⟩

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Three collinear red points `[0, 1, 2]` and three collinear blue points `[3, 4, 5]` on the
horizontal axis form a balanced Euclidean matching. -/
theorem witness_balanced_euclidean_three :
    let e₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x, 0]
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀ 0, e₀ 1, e₀ 2]
    let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀ 3, e₀ 4, e₀ 5]
    3 ≤ (Set.range a).ncard ∧ 3 ≤ (Set.range b).ncard ∧ IsBalancedMatching dist a b := by
  intro e₀ a b
  have ha_inj : Function.Injective a := by
    intro i j hij
    have h0 : (a i) 0 = (a j) 0 := congrArg (fun p ↦ p 0) hij
    fin_cases i <;> fin_cases j <;> simp [a, e₀] at h0 ⊢
  have hb_inj : Function.Injective b := by
    intro i j hij
    have h0 : (b i) 0 = (b j) 0 := congrArg (fun p ↦ p 0) hij
    fin_cases i <;> fin_cases j <;> simp [b, e₀] at h0 ⊢
  have ha_card : 3 ≤ (Set.range a).ncard := by
    rw [Set.ncard_range_of_injective ha_inj, Nat.card_fin]
  have hb_card : 3 ≤ (Set.range b).ncard := by
    rw [Set.ncard_range_of_injective hb_inj, Nat.card_fin]
  refine ⟨ha_card, hb_card, ?_⟩
  rw [isBalancedMatching_iff_additive]
  refine ⟨fun i ↦ -((a i) 0), fun j ↦ (b j) 0, fun i j ↦ ?_⟩
  have hle : (a i) 0 ≤ (b j) 0 := by
    fin_cases i <;> fin_cases j <;> norm_num [a, b, e₀]
  have hy_a : (a i) 1 = 0 := by fin_cases i <;> simp [a, e₀]
  have hy_b : (b j) 1 = 0 := by fin_cases j <;> simp [b, e₀]
  rw [distMatrix_apply, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, hy_a, hy_b, sub_self, zero_pow two_ne_zero, add_zero]
  have hsq : ((a i) 0 - (b j) 0) ^ 2 = ((b j) 0 - (a i) 0) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (sub_nonneg.mpr hle)]
  ring

/-- Interleaved collinear red points `[0, 2, 4]` and blue points `[1, 3, 5]` on the horizontal
axis are not a balanced Euclidean matching. -/
theorem witness_not_balanced_euclidean_interleaved :
    let e₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[x, 0]
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀ 0, e₀ 2, e₀ 4]
    let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e₀ 1, e₀ 3, e₀ 5]
    3 ≤ (Set.range a).ncard ∧ 3 ≤ (Set.range b).ncard ∧ ¬IsBalancedMatching dist a b := by
  intro e₀ a b
  have ha_inj : Function.Injective a := by
    intro i j hij
    have h0 : (a i) 0 = (a j) 0 := congrArg (fun p ↦ p 0) hij
    fin_cases i <;> fin_cases j <;> simp [a, e₀] at h0 ⊢
  have hb_inj : Function.Injective b := by
    intro i j hij
    have h0 : (b i) 0 = (b j) 0 := congrArg (fun p ↦ p 0) hij
    fin_cases i <;> fin_cases j <;> simp [b, e₀] at h0 ⊢
  have ha_card : 3 ≤ (Set.range a).ncard := by
    rw [Set.ncard_range_of_injective ha_inj, Nat.card_fin]
  have hb_card : 3 ≤ (Set.range b).ncard := by
    rw [Set.ncard_range_of_injective hb_inj, Nat.card_fin]
  refine ⟨ha_card, hb_card, fun hM ↦ ?_⟩
  have hrect := (isBalancedMatching_iff_distMatrix_rect dist a b).mp hM 0 1 0 1
  simp only [distMatrix_apply] at hrect
  have hdist : ∀ x y : ℝ, dist (e₀ x) (e₀ y) = |x - y| := fun x y ↦ by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, e₀, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
      zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
  simp only [a, b, Matrix.cons_val_zero, Matrix.cons_val_one, hdist] at hrect
  norm_num at hrect

/-- Three collinear points along the horizontal axis and three collinear points along the vertical
axis form a balanced matching for squared Euclidean distance. -/
theorem witness_balanced_sqDist_orthogonal :
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 0], !₂[2, 0]]
    let b : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 1], !₂[0, 2], !₂[0, 3]]
    (Set.range a).Nontrivial ∧ (Set.range b).Nontrivial ∧ IsBalancedMatching sqDist a b := by
  intro a b
  have ha_nt : (Set.range a).Nontrivial := by
    refine ⟨a 0, ⟨0, rfl⟩, a 1, ⟨1, rfl⟩, fun heq ↦ ?_⟩
    have h0 : (a 0) 0 = (a 1) 0 := congrArg (fun p ↦ p 0) heq
    norm_num [a] at h0
  have hb_nt : (Set.range b).Nontrivial := by
    refine ⟨b 0, ⟨0, rfl⟩, b 1, ⟨1, rfl⟩, fun heq ↦ ?_⟩
    have h1 : (b 0) 1 = (b 1) 1 := congrArg (fun p ↦ p 1) heq
    norm_num [b] at h1
  refine ⟨ha_nt, hb_nt, ?_⟩
  rw [isBalancedMatching_sqDist_iff_inner_eq_zero]
  intro i k j l
  have ha_1 : ∀ r : Fin 3, (a r) 1 = 0 := fun r ↦ by fin_cases r <;> norm_num [a]
  have hb_0 : ∀ s : Fin 3, (b s) 0 = 0 := fun s ↦ by fin_cases s <;> norm_num [b]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, ha_1, hb_0, sub_zero, mul_zero,
    zero_mul, add_zero]

end Papers.arxiv_2607_10070
