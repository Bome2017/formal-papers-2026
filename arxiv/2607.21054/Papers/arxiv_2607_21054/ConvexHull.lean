module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21054.ShadowBox
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Hull Characterization of Trivial Shadows in `Ã₂`

Formalizes the isometry and panel-preservation properties of the left action of `Ã₂`, boundary
shadows `(0, 0)` and `(1, 0)`, automorphism symmetries (`swap12Aut`, `shiftAut`) on coordinates
and Bruhat order, corner alcove sets, and the convex hull characterizations `convexlemma` (`m = 0`)
and `convex` (`m ≥ 1`) under standard Lean axioms.

## Source correspondence

- `Shadows.tex` (`arXiv:2607.21054`): Remark `typepreserved`
  (`122–124`), Section 6.1 `convex` (`1370–1381`), boundary cases (`1392`), and `convexlemma`
  (`1397–1489`).

## Formalization Notes

None in the definitions and statements formalized in this module.
-/

public section

namespace Papers.arxiv_2607_21054

private theorem zmod3_cases (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]

/-! ### Left-action isometry and panel-type preservation -/

private theorem inner_orthRefl_self (γ x : E) :
    inner ℝ (orthRefl γ x) (orthRefl γ x) = inner ℝ x x := by
  by_cases hγ : γ = 0
  · subst hγ; simp [orthRefl_apply, coroot_def]
  · have hpos : inner ℝ γ γ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hγ)
    simp only [orthRefl_apply, coroot_def, inner_sub_left, inner_sub_right, smul_smul,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm γ x]; field_simp [hpos]; ring

/-- Every orthogonal reflection `orthRefl γ` is an isometry of `E`. -/
theorem orthRefl_isometry (γ : E) : Isometry (orthRefl γ) := by
  rw [isometry_iff_dist_eq]; intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub (orthRefl γ) x y]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  exact inner_orthRefl_self γ (x - y)

/-- Every affine reflection `affineRefl γ k` is an isometry of `E`. -/
theorem affineRefl_isometry (γ : E) (k : ℤ) : Isometry (affineRefl γ k) := by
  rw [isometry_iff_dist_eq]; intro x y
  have hsub : affineRefl γ k x - affineRefl γ k y = orthRefl γ x - orthRefl γ y := by
    simp only [affineRefl_apply, orthRefl_apply, sub_smul]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub, ← dist_eq_norm, ← dist_eq_norm]
  exact (orthRefl_isometry γ).dist_eq x y

/-- Left multiplication by `w ∈ Ã₂` acts on `E` by an isometry (`typepreserved`). -/
theorem toAffineWeyl_isometry (w : W) : Isometry (toAffineWeyl w).1 := by
  refine cs.simple_induction_left (p := fun u ↦ Isometry (toAffineWeyl u).1) w ?_ ?_
  · simpa using isometry_id
  · intro u i ih
    rw [map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, ← s_def]
    rcases zmod3_cases i with rfl | rfl | rfl
    · rw [toAffineWeyl_s0]; exact (affineRefl_isometry rootAlphaBeta 1).comp ih
    · rw [toAffineWeyl_s1]; exact (affineRefl_isometry rootBeta 0).comp ih
    · rw [toAffineWeyl_s2]; exact (affineRefl_isometry rootAlpha 0).comp ih

/-- Left multiplication by `w` preserves Euclidean distances between alcove barycenters. -/
theorem dist_barycenter_mul_left (w x y : W) :
    dist (barycenter (w * x)) (barycenter (w * y)) = dist (barycenter x) (barycenter y) := by
  rw [barycenter_mul, barycenter_mul]
  exact (toAffineWeyl_isometry w).dist_eq (barycenter x) (barycenter y)

/-- Left multiplication by `w` maps a panel of type `i` at `x` to the panel of type `i` at
`w * x`. -/
theorem panelSet_image_mul_left (w x : W) (i : ZMod 3) :
    (w * ·) '' cs.panelSet x i = cs.panelSet (w * x) i := by
  ext y; simp only [Set.mem_image, cs.mem_panelSet_iff]
  constructor
  · rintro ⟨z, rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr (mul_assoc _ _ _).symm]
  · rintro (rfl | rfl)
    exacts [⟨x, Or.inl rfl, rfl⟩, ⟨x * cs.simple i, Or.inr rfl, (mul_assoc _ _ _).symm⟩]

/-- Left multiplication by `w` transports closed alcoves via `(toAffineWeyl w).1`. -/
theorem closedAlcove_mul_left (w x : W) :
    closedAlcove (w * x) = (toAffineWeyl w).1 '' closedAlcove x := by
  simp only [closedAlcove_def, map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul,
    Set.image_image, Function.comp_apply]

/-! ### Boundary shadows and diagram automorphism symmetries -/

/-- The shadow of `(0, 0) = 1` is the singleton `{1}`. -/
theorem Sh_coord_zero_zero : Sh (coord 0 0) = {1} := by
  ext x; rw [coord_zero_zero, mem_Sh_iff_bruhatLE, cs.bruhatLE_one_iff, Set.mem_singleton_iff]

/-- The shadow of `(1, 0) = s₀` is `{1, s₀}`. -/
theorem Sh_coord_one_zero : Sh (coord 1 0) = {1, s 0} := by
  have hc : coord 1 0 = s 0 := by
    rw [coord_eq_wordProd_normalFormWord le_rfl le_rfl]
    simp [normalFormWord_def, gammaWord_succ, gammaWord_zero, deltaWord_zero,
      cs.wordProd_cons, cs.wordProd_nil, ← s_def]
  rw [hc, Sh_def, s_def, cs.trivialShadow_simple]

private theorem barycenter0_coords :
    barycenter0.1.ofLp 0 = 1 / 3 ∧ barycenter0.1.ofLp 1 = 0 ∧ barycenter0.1.ofLp 2 = -1 / 3 := by
  have h := barycenter_coordEven_coords (by decide : Even (0 : ℤ)) 0
  rw [coordEven_zero_zero, barycenter_one, epsParity_zero] at h
  push_cast at h; exact ⟨by linarith, by linarith, by linarith⟩

/-- Action of `swap12Aut` on alcove barycenters: `(x₀, x₁, x₂) ↦ (-x₂, -x₁, -x₀)`. -/
theorem barycenter_swap12Aut (w : W) :
    (barycenter (swap12Aut w)).1.ofLp 0 = -(barycenter w).1.ofLp 2 ∧
    (barycenter (swap12Aut w)).1.ofLp 1 = -(barycenter w).1.ofLp 1 ∧
    (barycenter (swap12Aut w)).1.ofLp 2 = -(barycenter w).1.ofLp 0 := by
  refine cs.simple_induction_left (p := fun u ↦
    (barycenter (swap12Aut u)).1.ofLp 0 = -(barycenter u).1.ofLp 2 ∧
    (barycenter (swap12Aut u)).1.ofLp 1 = -(barycenter u).1.ofLp 1 ∧
    (barycenter (swap12Aut u)).1.ofLp 2 = -(barycenter u).1.ofLp 0) w ?_ ?_
  · rw [map_one, barycenter_one]; have hb0 := barycenter0_coords
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro u i ih
    rw [← s_def, map_mul, swap12Aut_simple, barycenter_mul, barycenter_mul]
    rcases zmod3_cases i with rfl | rfl | rfl
    · rw [show -(0 : ZMod 3) = 0 by decide, toAffineWeyl_s0]
      have hL := affineRefl_rootAlphaBeta_coord 1 (barycenter (swap12Aut u))
      have hR := affineRefl_rootAlphaBeta_coord 1 (barycenter u)
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [show -(1 : ZMod 3) = 2 by decide, toAffineWeyl_s2, toAffineWeyl_s1]
      have hL := affineRefl_rootAlpha_coord 0 (barycenter (swap12Aut u))
      have hR := affineRefl_rootBeta_coord 0 (barycenter u)
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [show -(2 : ZMod 3) = 1 by decide, toAffineWeyl_s1, toAffineWeyl_s2]
      have hL := affineRefl_rootBeta_coord 0 (barycenter (swap12Aut u))
      have hR := affineRefl_rootAlpha_coord 0 (barycenter u)
      exact ⟨by linarith, by linarith, by linarith⟩

private theorem epsParity_sub_two_mul (m k : ℤ) : epsParity (m - 2 * k) = epsParity m := by
  simpa [sub_eq_add_neg, mul_neg] using epsParity_add_two_mul m (-k)
private theorem epsParity_neg (m : ℤ) : epsParity (-m) = epsParity m := by simp [epsParity_def]
private theorem epsParity_add_one (m : ℤ) : epsParity (m + 1) = 1 - epsParity m := by
  by_cases hm : Even m <;> simp [epsParity_def, hm]
private theorem epsParity_sub_one (m : ℤ) : epsParity (m - 1) = 1 - epsParity m := by
  rw [show m - 1 = (m + 1) + 2 * (-1) by ring, epsParity_add_two_mul, epsParity_add_one]
private theorem epsParity_neg_epsParity (m : ℤ) : epsParity (-epsParity m) = epsParity m := by
  rcases epsParity_zero_or_one m with h | h <;> simp [h]

/-- Effect of `swap12Aut` on even-coordinate elements: `(n, m) ↦ (n, -n - m)`. -/
theorem swap12Aut_coordEven {n : ℤ} (hn : Even n) (m : ℤ) :
    swap12Aut (coordEven n m) = coordEven n (-n - m) := by
  apply barycenter_injective
  have hb1 := barycenter_coordEven_coords hn m
  have hb2 := barycenter_coordEven_coords hn (-n - m)
  have hs := barycenter_swap12Aut (coordEven n m)
  obtain ⟨k, rfl⟩ := hn
  have hepR : (epsParity (-(k + k) - m) : ℝ) = epsParity m := by exact_mod_cast (by
    rw [show -(k + k) - m = -m - 2 * k by ring, epsParity_sub_two_mul, epsParity_neg])
  push_cast at hb1 hb2; apply E_ext
  · linarith [hs.1, hb1.2.2, hb2.1, hepR]
  · linarith [hs.2.1, hb1.2.1, hb2.2.1]
  · linarith [hs.2.2, hb1.1, hb2.2.2, hepR]

/-- For every `m : ℤ`, `swap12Aut (coord 1 m) = coord (m + 1) 0`. -/
theorem swap12Aut_coord_one (m : ℤ) : swap12Aut (coord 1 m) = coord (m + 1) 0 := by
  rw [coord_of_odd (by decide : Odd (1 : ℤ)), coordInv_fst, coordInv_snd]
  have hev : Even (1 + m + 1 - epsParity m) := by
    obtain ⟨k, hk⟩ := even_sub_epsParity m; exact ⟨k + 1, by linarith⟩
  rw [swap12Aut_coordEven hev (-m - 1),
    show -(1 + m + 1 - epsParity m) - (-m - 1) = epsParity m - 1 by ring]
  by_cases hm : Even m
  · have hep : epsParity m = 0 := by simp [epsParity_def, hm]
    have hodd : Odd (m + 1) := by obtain ⟨k, rfl⟩ := hm; exact ⟨k, by ring⟩
    rw [coord_of_odd hodd, coordInv_fst, coordInv_snd, epsParity_zero, hep]; congr 1; ring
  · have hodd : Odd m := Int.not_even_iff_odd.mp hm
    have hep : epsParity m = 1 := by simp [epsParity_def, hm]
    have hev' : Even (m + 1) := by obtain ⟨k, rfl⟩ := hodd; exact ⟨k + 1, by ring⟩
    rw [coord_of_even hev', hep]; congr 1; ring

private theorem swap12Aut_wordProd (ω : List (ZMod 3)) :
    swap12Aut (cs.wordProd ω) = cs.wordProd (ω.map (-·)) := by
  induction ω with
  | nil => simp [cs.wordProd_nil]
  | cons a t ih => simp [cs.wordProd_cons, ← s_def, ih]

private theorem aut_bruhatLE_iff (φ : W ≃* W) (f : ZMod 3 ≃ ZMod 3)
    (hφ : ∀ ω : List (ZMod 3), φ (cs.wordProd ω) = cs.wordProd (ω.map f))
    {x y : W} : cs.BruhatLE (φ x) (φ y) ↔ cs.BruhatLE x y := by
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced y
  have hφ_symm (l : List (ZMod 3)) : φ.symm (cs.wordProd l) = cs.wordProd (l.map f.symm) := by
    apply φ.injective; rw [φ.apply_symm_apply, hφ, List.map_map]; simp [Function.comp_def]
  have hlen : cs.length (φ (cs.wordProd ω)) = ω.length := by
    apply le_antisymm
    · rw [hφ]; simpa using cs.length_wordProd_le (ω.map f)
    · obtain ⟨ω', hred', hprod'⟩ := cs.exists_isReduced (φ (cs.wordProd ω))
      have h1 := cs.length_wordProd_le (ω'.map f.symm)
      rw [← hφ_symm, ← hprod', φ.symm_apply_apply, List.length_map, ← hred'.eq, ← hprod'] at h1
      exact hred.eq ▸ h1
  have hred_map : cs.IsReduced (ω.map f) := by
    rw [CoxeterSystem.IsReduced, ← hφ, List.length_map, hlen]
  rw [hφ, cs.bruhatLE_iff_exists_sublist_wordProd_eq hred_map,
    cs.bruhatLE_iff_exists_sublist_wordProd_eq hred]
  constructor
  · rintro ⟨σ, hσ, hprod⟩
    exact ⟨σ.map f.symm, by simpa [List.map_map, Function.comp_def] using hσ.map f.symm,
      by rw [← hφ_symm, hprod, φ.symm_apply_apply]⟩
  · rintro ⟨σ, hσ, hprod⟩; exact ⟨σ.map f, hσ.map f, by rw [← hφ, hprod]⟩

/-- `shiftAut k` preserves the Bruhat order on `Ã₂`. -/
theorem shiftAut_bruhatLE_iff (k : ZMod 3) {x y : W} :
    cs.BruhatLE (shiftAut k x) (shiftAut k y) ↔ cs.BruhatLE x y :=
  aut_bruhatLE_iff (shiftAut k) (Equiv.addRight k) (shiftAut_wordProd k)

/-- `shiftAut k` preserves trivial shadows on `Ã₂`. -/
theorem shiftAut_mem_Sh_iff (k : ZMod 3) {w x : W} :
    shiftAut k x ∈ Sh (shiftAut k w) ↔ x ∈ Sh w := by
  rw [mem_Sh_iff_bruhatLE, mem_Sh_iff_bruhatLE]; exact shiftAut_bruhatLE_iff k

/-- `swap12Aut` preserves the Bruhat order on `Ã₂`. -/
theorem swap12Aut_bruhatLE_iff {x y : W} :
    cs.BruhatLE (swap12Aut x) (swap12Aut y) ↔ cs.BruhatLE x y :=
  aut_bruhatLE_iff swap12Aut (Equiv.neg (ZMod 3)) swap12Aut_wordProd

/-- `swap12Aut` preserves trivial shadows on `Ã₂`. -/
theorem swap12Aut_mem_Sh_iff {w x : W} :
    swap12Aut x ∈ Sh (swap12Aut w) ↔ x ∈ Sh w := by
  rw [mem_Sh_iff_bruhatLE, mem_Sh_iff_bruhatLE]; exact swap12Aut_bruhatLE_iff

private theorem barycenter_shiftAut_one_coords (w : W) :
    (barycenter (shiftAut 1 w)).1.ofLp 0 = (barycenter w).1.ofLp 1 + 1 / 3 ∧
    (barycenter (shiftAut 1 w)).1.ofLp 1 = (barycenter w).1.ofLp 2 + 1 / 3 ∧
    (barycenter (shiftAut 1 w)).1.ofLp 2 = (barycenter w).1.ofLp 0 - 2 / 3 := by
  refine cs.simple_induction_left (p := fun u ↦
    (barycenter (shiftAut 1 u)).1.ofLp 0 = (barycenter u).1.ofLp 1 + 1 / 3 ∧
    (barycenter (shiftAut 1 u)).1.ofLp 1 = (barycenter u).1.ofLp 2 + 1 / 3 ∧
    (barycenter (shiftAut 1 u)).1.ofLp 2 = (barycenter u).1.ofLp 0 - 2 / 3) w ?_ ?_
  · rw [map_one, barycenter_one]; have hb0 := barycenter0_coords
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro u i ih
    rw [← s_def, map_mul, shiftAut_simple, barycenter_mul, barycenter_mul]
    rcases zmod3_cases i with rfl | rfl | rfl
    · rw [show (0 : ZMod 3) + 1 = 1 by decide, toAffineWeyl_s1, toAffineWeyl_s0]
      have hL := affineRefl_rootBeta_coord 0 (barycenter (shiftAut 1 u))
      have hR := affineRefl_rootAlphaBeta_coord 1 (barycenter u)
      push_cast at hL hR; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [show (1 : ZMod 3) + 1 = 2 by decide, toAffineWeyl_s2, toAffineWeyl_s1]
      have hL := affineRefl_rootAlpha_coord 0 (barycenter (shiftAut 1 u))
      have hR := affineRefl_rootBeta_coord 0 (barycenter u)
      push_cast at hL hR; exact ⟨by linarith, by linarith, by linarith⟩
    · rw [show (2 : ZMod 3) + 1 = 0 by decide, toAffineWeyl_s0, toAffineWeyl_s2]
      have hL := affineRefl_rootAlphaBeta_coord 1 (barycenter (shiftAut 1 u))
      have hR := affineRefl_rootAlpha_coord 0 (barycenter u)
      push_cast at hL hR; exact ⟨by linarith, by linarith, by linarith⟩

private theorem shiftAut_one_aux {n : ℤ} (hn : Even n) (m : ℤ) :
    Even (-n - m + epsParity m) ∧ epsParity (n - epsParity m) = epsParity m :=
  ⟨by rw [show -n - m + epsParity m = -n - (m - epsParity m) by ring]
      exact hn.neg.sub (even_sub_epsParity m),
   by obtain ⟨k, rfl⟩ := hn
      rw [show k + k - epsParity m = -epsParity m + 2 * k by ring,
        epsParity_add_two_mul, epsParity_neg_epsParity]⟩

/-- Effect of `shiftAut 1` on even-coordinate elements. -/
theorem shiftAut_one_coordEven {n : ℤ} (hn : Even n) (m : ℤ) :
    shiftAut 1 (coordEven n m) = coordEven (-n - m + epsParity m) (n - epsParity m) := by
  apply barycenter_injective
  obtain ⟨hn', hep⟩ := shiftAut_one_aux hn m
  have hb0 := barycenter_coordEven_coords hn m
  have hb1 := barycenter_coordEven_coords hn' (n - epsParity m)
  have hs := barycenter_shiftAut_one_coords (coordEven n m)
  have hepR : (epsParity (n - epsParity m) : ℝ) = epsParity m := by exact_mod_cast hep
  push_cast at hb1; apply E_ext
  · linarith [hs.1, hb0.2.1, hb1.1, hepR]
  · linarith [hs.2.1, hb0.2.2, hb1.2.1, hepR]
  · linarith [hs.2.2, hb0.1, hb1.2.2, hepR]

/-- Effect of `shiftAut 2` on even-coordinate elements. -/
theorem shiftAut_two_coordEven {n : ℤ} (hn : Even n) (m : ℤ) :
    shiftAut 2 (coordEven n m) = coordEven (m + epsParity m) (-n - m) := by
  have hcomp : (shiftAut 2).toMonoidHom =
      (shiftAut 1).toMonoidHom.comp (shiftAut 1).toMonoidHom := by
    apply cs.ext_simple; intro i
    simp [← s_def, add_assoc, show (1 : ZMod 3) + 1 = 2 by decide]
  have hcomp' : shiftAut 2 (coordEven n m) = shiftAut 1 (shiftAut 1 (coordEven n m)) :=
    DFunLike.congr_fun hcomp (coordEven n m)
  obtain ⟨hn1, hep1⟩ := shiftAut_one_aux hn m
  rw [hcomp', shiftAut_one_coordEven hn m, shiftAut_one_coordEven hn1 (n - epsParity m), hep1]
  congr 1; all_goals ring

/-! ### Corner alcove lists, distinctness, and polytopes -/

/-- The four corner coordinate pairs of the convex hull of `Sh (coord n 0)` (`n ≥ 2`). -/
def convexCornersZero (n : ℤ) : List (ℤ × ℤ) :=
  [(n, 0), (2, 1 - n), (0, 2 - n), (2 - n - epsParity n, n - 1)]

/-- Unfolding lemma for `convexCornersZero`. -/
theorem convexCornersZero_def (n : ℤ) : convexCornersZero n =
    [(n, 0), (2, 1 - n), (0, 2 - n), (2 - n - epsParity n, n - 1)] := by rfl

/-- The six corner coordinate pairs of the convex hull of `Sh (coord n m)` (`n ≥ 2, m ≥ 1`). -/
def convexCornersPos (n m : ℤ) : List (ℤ × ℤ) :=
  [(n, m), (3 - n + epsParity n, n + m - 3 + epsParity n),
   (3 - n - m - epsParity n + epsParity m, n - 2 - epsParity n - epsParity m), (n + 1, m - 2),
   (2 - n - epsParity n, n + m - 1 - epsParity n),
   (2 - n - m - epsParity n + epsParity m, n - epsParity n - epsParity m)]

/-- Unfolding lemma for `convexCornersPos`. -/
theorem convexCornersPos_def (n m : ℤ) : convexCornersPos n m =
    [(n, m), (3 - n + epsParity n, n + m - 3 + epsParity n),
     (3 - n - m - epsParity n + epsParity m, n - 2 - epsParity n - epsParity m), (n + 1, m - 2),
     (2 - n - epsParity n, n + m - 1 - epsParity n),
     (2 - n - m - epsParity n + epsParity m, n - epsParity n - epsParity m)] := by rfl

/-- The set of barycenters of the four corner alcoves for `Sh (coord n 0)`. -/
noncomputable def cornerAlcovesZero (n : ℤ) : Set E :=
  (fun p : ℤ × ℤ ↦ barycenter (coord p.1 p.2)) '' {p | p ∈ convexCornersZero n}

/-- Unfolding lemma for `cornerAlcovesZero`. -/
theorem cornerAlcovesZero_def (n : ℤ) : cornerAlcovesZero n =
    (fun p : ℤ × ℤ ↦ barycenter (coord p.1 p.2)) '' {p | p ∈ convexCornersZero n} := by rfl

/-- The set of barycenters of the six corner alcoves for `Sh (coord n m)`. -/
noncomputable def cornerAlcovesPos (n m : ℤ) : Set E :=
  (fun p : ℤ × ℤ ↦ barycenter (coord p.1 p.2)) '' {p | p ∈ convexCornersPos n m}

/-- Unfolding lemma for `cornerAlcovesPos`. -/
theorem cornerAlcovesPos_def (n m : ℤ) : cornerAlcovesPos n m =
    (fun p : ℤ × ℤ ↦ barycenter (coord p.1 p.2)) '' {p | p ∈ convexCornersPos n m} := by rfl

private theorem parity_cases (x : ℤ) :
    (∃ q : ℤ, x = 2 * q ∧ epsParity x = 0) ∨ (∃ q : ℤ, x = 2 * q + 1 ∧ epsParity x = 1) := by
  rcases Int.even_or_odd x with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨q, by ring, by rw [show q + q = 2 * q by ring, epsParity_two_mul]⟩
  · exact Or.inr ⟨q, rfl, epsParity_two_mul_add_one q⟩

/-- For `n ≥ 2`, the four pairs in `convexCornersZero n` are pairwise distinct. -/
theorem convexCornersZero_nodup {n : ℤ} (hn : 2 ≤ n) : (convexCornersZero n).Nodup := by
  rw [convexCornersZero_def]
  rcases parity_cases n with ⟨qn, rfl, hen⟩ | ⟨qn, rfl, hen⟩ <;>
    (rw [hen]; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
      or_false, not_or, Prod.mk.injEq, List.nodup_nil, and_true]
     refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> rintro ⟨h1, h2⟩ <;> omega)

/-- For `n ≥ 2` and `m ≥ 1`, the six pairs in `convexCornersPos n m` are pairwise distinct. -/
theorem convexCornersPos_nodup {n m : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (convexCornersPos n m).Nodup := by
  rw [convexCornersPos_def]
  rcases parity_cases n with ⟨qn, rfl, hen⟩ | ⟨qn, rfl, hen⟩ <;>
    rcases parity_cases m with ⟨qm, rfl, hem⟩ | ⟨qm, rfl, hem⟩ <;>
    (rw [hen, hem]; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
      or_false, not_or, Prod.mk.injEq, List.nodup_nil, and_true]
     refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
       rintro ⟨h1, h2⟩ <;> omega)

private theorem barycenter_coord_odd_coords {a : ℤ} (ha : Odd a) (b : ℤ) :
    6 * (barycenter (coord a b)).1.ofLp 0 = 2 * (a : ℝ) + b + 2 - epsParity b ∧
    6 * (barycenter (coord a b)).1.ofLp 1 = -(a : ℝ) + b + 1 + epsParity b ∧
    6 * (barycenter (coord a b)).1.ofLp 2 = -(a : ℝ) - 2 * b - 3 := by
  rw [coord_of_odd ha]
  have ha' : Even (coordInv a b).1 := (even_coordInv_fst_iff a b).mpr (Int.not_even_iff_odd.mpr ha)
  have hb := barycenter_coordEven_coords ha' (coordInv a b).2
  have hep : (epsParity (-b - 1) : ℝ) = 1 - epsParity b := by
    exact_mod_cast (by
      linarith [epsParity_add_neg_sub_one b] : epsParity (-b - 1) = 1 - epsParity b)
  simp only [coordInv_fst, coordInv_snd] at hb ⊢; push_cast at hb
  exact ⟨by linarith [hb.1, hep], by linarith [hb.2.1], by linarith [hb.2.2, hep]⟩

private noncomputable def vecE6 (x₀ x₁ x₂ : ℝ) (h : x₀ + x₁ + x₂ = 0) : E :=
  vecE (x₀ / 6) (x₁ / 6) (x₂ / 6) (by linarith)

private theorem six_mul_vecE6 {x₀ x₁ x₂ : ℝ} (h : x₀ + x₁ + x₂ = 0) :
    6 * (vecE6 x₀ x₁ x₂ h).1.ofLp 0 = x₀ ∧ 6 * (vecE6 x₀ x₁ x₂ h).1.ofLp 1 = x₁ ∧
    6 * (vecE6 x₀ x₁ x₂ h).1.ofLp 2 = x₂ := by
  refine ⟨?_, ?_, ?_⟩ <;> · simp [vecE6]; ring

private theorem barycenter_coord_eq_vecE6_of_even {a : ℤ} (ha : Even a) (b : ℤ)
    {x₀ x₁ x₂ : ℝ} (hsum : x₀ + x₁ + x₂ = 0)
    (h0 : x₀ = 2 * (a : ℝ) + b + 2 - epsParity b) (h1 : x₁ = -((a : ℝ) + 2 * b)) :
    barycenter (coord a b) = vecE6 x₀ x₁ x₂ hsum := by
  rw [coord_of_even ha]; have hb := barycenter_coordEven_coords ha b; have hs := six_mul_vecE6 hsum
  apply E_ext <;> linarith [hb.1, hb.2.1, hb.2.2, hs.1, hs.2.1, hs.2.2]

private theorem barycenter_coord_eq_vecE6_of_odd {a : ℤ} (ha : Odd a) (b : ℤ)
    {x₀ x₁ x₂ : ℝ} (hsum : x₀ + x₁ + x₂ = 0)
    (h0 : x₀ = 2 * (a : ℝ) + b + 2 - epsParity b) (h1 : x₁ = -(a : ℝ) + b + 1 + epsParity b) :
    barycenter (coord a b) = vecE6 x₀ x₁ x₂ hsum := by
  have hb := barycenter_coord_odd_coords ha b; have hs := six_mul_vecE6 hsum
  apply E_ext <;> linarith [hb.1, hb.2.1, hb.2.2, hs.1, hs.2.1, hs.2.2]

private theorem mem_convexHull_of_segment_mem {S : Set E} {x y : E} (hx : x ∈ convexHull ℝ S)
    (hy : y ∈ convexHull ℝ S) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ convexHull ℝ S :=
  (convex_convexHull ℝ S) hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

private theorem six_mul_segment_coord (i : Fin 3) (t : ℝ) (x y : E) :
    6 * ((1 - t) • x + t • y).1.ofLp i = (1 - t) * (6 * x.1.ofLp i) + t * (6 * y.1.ofLp i) := by
  have h : ((1 - t) • x + t • y).1.ofLp i = (1 - t) * x.1.ofLp i + t * y.1.ofLp i := rfl
  rw [h]; ring

private theorem epsParity_bounds (x : ℤ) :
    (0 : ℝ) ≤ epsParity x ∧ (epsParity x : ℝ) ≤ 1 := by
  rcases epsParity_zero_or_one x with h | h <;> rw [h] <;> norm_num

private theorem convex_halfSpace (i : Fin 3) (s c : ℝ) :
    Convex ℝ {v : E | c ≤ s * v.1.ofLp i} := by
  intro x hx y hy a b ha hb hab
  change c ≤ s * (a * x.1.ofLp i + b * y.1.ofLp i)
  calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    _ ≤ a * (s * x.1.ofLp i) + b * (s * y.1.ofLp i) :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = s * (a * x.1.ofLp i + b * y.1.ofLp i) := by ring

private theorem convex_halfSpace_ge (i : Fin 3) (c : ℝ) :
    Convex ℝ {v : E | 6 * v.1.ofLp i ≤ c} := by
  simpa [neg_le_neg_iff] using convex_halfSpace i (-6) (-c)

private theorem cornerAlcovesZero_eq_four (n : ℤ) :
    let L₀ : ℝ := 4 - n - epsParity n; let L₁ : ℝ := -(n : ℝ) + epsParity n
    let H₁ : ℝ := 2 * (n : ℝ) - 4; let L₂ : ℝ := -(n : ℝ) - 2 - epsParity n
    cornerAlcovesZero n =
      { vecE6 (-L₁ - L₂) L₁ L₂ (by ring), vecE6 (-H₁ - L₂) H₁ L₂ (by ring),
        vecE6 L₀ H₁ (-L₀ - H₁) (by ring), vecE6 L₀ L₁ (-L₀ - L₁) (by ring) } := by
  intro L₀ L₁ H₁ L₂
  have h1 : barycenter (coord n 0) = vecE6 (-L₁ - L₂) L₁ L₂ (by ring) := by
    rcases Int.even_or_odd n with hn | hn
    · have hen : (epsParity n : ℝ) = 0 := by simp [epsParity_def, hn]
      exact barycenter_coord_eq_vecE6_of_even hn 0 _ (by simp [L₁, L₂, hen]; ring)
        (by simp [L₁, hen])
    · have hen : (epsParity n : ℝ) = 1 := by simp [epsParity_def, Int.not_even_iff_odd.mpr hn]
      exact barycenter_coord_eq_vecE6_of_odd hn 0 _ (by simp [L₁, L₂, hen]; ring)
        (by simp [L₁, hen])
  have h2 : barycenter (coord 2 (1 - n)) = vecE6 (-H₁ - L₂) H₁ L₂ (by ring) := by
    have h1nR : (epsParity (1 - n) : ℝ) = 1 - epsParity n := by
      exact_mod_cast (by rw [show 1 - n = -(n - 1) by ring, epsParity_neg, epsParity_sub_one])
    refine barycenter_coord_eq_vecE6_of_even (by decide) (1 - n) _ ?_ ?_ <;>
      · push_cast; simp only [H₁, L₂]; linarith [h1nR]
  have h3 : barycenter (coord 0 (2 - n)) = vecE6 L₀ H₁ (-L₀ - H₁) (by ring) := by
    have h2nR : (epsParity (2 - n) : ℝ) = epsParity n := by
      exact_mod_cast (by
        rw [show 2 - n = -n + 2 * 1 by ring, epsParity_add_two_mul, epsParity_neg])
    refine barycenter_coord_eq_vecE6_of_even (by decide) (2 - n) _ ?_ ?_ <;>
      · push_cast; simp only [L₀, H₁]; linarith [h2nR]
  have h4 : barycenter (coord (2 - n - epsParity n) (n - 1)) =
      vecE6 L₀ L₁ (-L₀ - L₁) (by ring) := by
    obtain ⟨k, hk⟩ := even_add_epsParity n
    have hn1R : (epsParity (n - 1) : ℝ) = 1 - epsParity n := by exact_mod_cast epsParity_sub_one n
    refine barycenter_coord_eq_vecE6_of_even ⟨1 - k, by linarith⟩ (n - 1) _ ?_ ?_ <;>
      · push_cast; simp only [L₀, L₁]; linarith [hn1R]
  ext v; simp only [cornerAlcovesZero_def, convexCornersZero_def, Set.mem_image,
    Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff, h1, h2, h3, h4]
  simp only [eq_comm (b := v)]

/-- Polytope characterization of `convexHull ℝ (cornerAlcovesZero n)` for `n ≥ 2`. -/
theorem mem_convexHull_cornerAlcovesZero_iff {n : ℤ} (hn : 2 ≤ n) (v : E) :
    v ∈ convexHull ℝ (cornerAlcovesZero n) ↔
      (4 : ℝ) - n - epsParity n ≤ 6 * v.1.ofLp 0 ∧
      -(n : ℝ) + epsParity n ≤ 6 * v.1.ofLp 1 ∧
      6 * v.1.ofLp 1 ≤ 2 * (n : ℝ) - 4 ∧
      -(n : ℝ) - 2 - epsParity n ≤ 6 * v.1.ofLp 2 := by
  set L₀ : ℝ := 4 - n - epsParity n; set L₁ : ℝ := -(n : ℝ) + epsParity n
  set H₁ : ℝ := 2 * (n : ℝ) - 4; set L₂ : ℝ := -(n : ℝ) - 2 - epsParity n
  have hset := cornerAlcovesZero_eq_four n; dsimp only at hset
  have hep01 := epsParity_bounds n; have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro hv
    have hmem := convexHull_min (s := cornerAlcovesZero n)
      (by rw [hset]; rintro x (rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, six_mul_vecE6] <;>
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hep01.1, hep01.2, hnR])
      (((convex_halfSpace 0 6 L₀).inter (convex_halfSpace 1 6 L₁)).inter
        ((convex_halfSpace_ge 1 H₁).inter (convex_halfSpace 2 6 L₂))) hv
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc] using hmem
  · rintro ⟨hv0, hv1l, hv1h, hv2⟩
    have hden1 : 0 < H₁ - L₁ := by linarith [hep01.2, hnR]
    let t : ℝ := (6 * v.1.ofLp 1 - L₁) / (H₁ - L₁)
    let p : E := (1 - t) • vecE6 (-L₁ - L₂) L₁ L₂ (by ring) + t • vecE6 (-H₁ - L₂) H₁ L₂ (by ring)
    let q : E := (1 - t) • vecE6 L₀ L₁ (-L₀ - L₁) (by ring) + t • vecE6 L₀ H₁ (-L₀ - H₁) (by ring)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden1.le
    have ht1 : t ≤ 1 := (div_le_one hden1).mpr (by linarith)
    have hp : p ∈ convexHull ℝ (cornerAlcovesZero n) := mem_convexHull_of_segment_mem
      (subset_convexHull ℝ _ (by rw [hset]; exact Or.inl rfl))
      (subset_convexHull ℝ _ (by rw [hset]; exact Or.inr (Or.inl rfl))) ht0 ht1
    have hq : q ∈ convexHull ℝ (cornerAlcovesZero n) := mem_convexHull_of_segment_mem
      (subset_convexHull ℝ _ (by rw [hset]; exact Or.inr (Or.inr (Or.inr rfl))))
      (subset_convexHull ℝ _ (by rw [hset]; exact Or.inr (Or.inr (Or.inl rfl)))) ht0 ht1
    have hseg : (1 - t) * L₁ + t * H₁ = 6 * v.1.ofLp 1 := by
      dsimp [t]; field_simp [hden1.ne']; ring
    have hp1 : 6 * p.1.ofLp 1 = 6 * v.1.ofLp 1 := by
      rw [six_mul_segment_coord, (six_mul_vecE6 _).2.1, (six_mul_vecE6 _).2.1, hseg]
    have hp2 : 6 * p.1.ofLp 2 = L₂ := by
      rw [six_mul_segment_coord, (six_mul_vecE6 _).2.2, (six_mul_vecE6 _).2.2]; ring
    have hq0 : 6 * q.1.ofLp 0 = L₀ := by
      rw [six_mul_segment_coord, (six_mul_vecE6 _).1, (six_mul_vecE6 _).1]; ring
    have hq1 : 6 * q.1.ofLp 1 = 6 * v.1.ofLp 1 := by
      rw [six_mul_segment_coord, (six_mul_vecE6 _).2.1, (six_mul_vecE6 _).2.1, hseg]
    have hq2 : 6 * q.1.ofLp 2 = -L₀ - 6 * v.1.ofLp 1 := by linarith [E_sum_coords q, hq0, hq1]
    have hden2 : 0 < -L₀ - 6 * v.1.ofLp 1 - L₂ := by linarith [hep01.1, hep01.2, hnR]
    let s : ℝ := (6 * v.1.ofLp 2 - L₂) / (-L₀ - 6 * v.1.ofLp 1 - L₂)
    have hv_eq : (1 - s) • p + s • q = v := by
      have h1 : 6 * ((1 - s) • p + s • q).1.ofLp 1 = 6 * v.1.ofLp 1 := by
        rw [six_mul_segment_coord, hp1, hq1]; ring
      have h2 : 6 * ((1 - s) • p + s • q).1.ofLp 2 = 6 * v.1.ofLp 2 := by
        rw [six_mul_segment_coord, hp2, hq2]; dsimp [s]; field_simp [hden2.ne']; ring
      have := E_sum_coords ((1 - s) • p + s • q); have := E_sum_coords v
      apply E_ext <;> linarith
    rw [← hv_eq]
    exact mem_convexHull_of_segment_mem hp hq (div_nonneg (by linarith) hden2.le)
      ((div_le_one hden2).mpr (by linarith [E_sum_coords v]))

private noncomputable def det2 (P Q R : E) : ℝ :=
  (Q.1.ofLp 0 - P.1.ofLp 0) * (R.1.ofLp 1 - P.1.ofLp 1) -
  (Q.1.ofLp 1 - P.1.ofLp 1) * (R.1.ofLp 0 - P.1.ofLp 0)

private theorem det2_cyc (P Q R : E) : det2 P Q R = det2 Q R P := by dsimp [det2]; ring
private theorem det2_swap23 (P Q R : E) : det2 P Q R = -det2 P R Q := by dsimp [det2]; ring

private theorem det2_barycentric_combo (P Q R v : E) :
    det2 v Q R • P + det2 P v R • Q + det2 P Q v • R = det2 P Q R • v := by
  have h0 : det2 v Q R * P.1.ofLp 0 + det2 P v R * Q.1.ofLp 0 + det2 P Q v * R.1.ofLp 0 =
      det2 P Q R * v.1.ofLp 0 := by dsimp [det2]; ring
  have h1 : det2 v Q R * P.1.ofLp 1 + det2 P v R * Q.1.ofLp 1 + det2 P Q v * R.1.ofLp 1 =
      det2 P Q R * v.1.ofLp 1 := by dsimp [det2]; ring
  have h2 : det2 v Q R * P.1.ofLp 2 + det2 P v R * Q.1.ofLp 2 + det2 P Q v * R.1.ofLp 2 =
      det2 P Q R * v.1.ofLp 2 := by
    linear_combination (det2 v Q R) * E_sum_coords P + (det2 P v R) * E_sum_coords Q +
      (det2 P Q v) * E_sum_coords R - (det2 P Q R) * E_sum_coords v - h0 - h1
  apply E_ext <;> simpa [Submodule.coe_add, Submodule.coe_smul] using
    (by first | exact h0 | exact h1 | exact h2)

private theorem mem_convexHull_triangle_of_det2 {S : Set E} {P Q R v : E}
    (hP : P ∈ S) (hQ : Q ∈ S) (hR : R ∈ S)
    (hΔ : 0 < det2 P Q R) (hα : 0 ≤ det2 v Q R) (hβ : 0 ≤ det2 P v R)
    (hγ : 0 ≤ det2 P Q v) : v ∈ convexHull ℝ S := by
  set α := det2 v Q R; set β := det2 P v R; set γ := det2 P Q v; set Δ := det2 P Q R
  have hsum : α + β + γ = Δ := by dsimp [α, β, γ, Δ, det2]; ring
  have hcomb : α • P + β • Q + γ • R = Δ • v := det2_barycentric_combo P Q R v
  by_cases hβγ : β + γ = 0
  · have h0 : β = 0 ∧ γ = 0 ∧ α = Δ := ⟨by linarith, by linarith, by linarith⟩
    rw [h0.2.2, h0.1, h0.2.1, zero_smul, zero_smul, add_zero, add_zero] at hcomb
    rw [(smul_right_inj hΔ.ne').mp hcomb.symm]; exact subset_convexHull ℝ S hP
  · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (add_nonneg hβ hγ) (Ne.symm hβγ)
    let s := γ / (β + γ); let u := (1 - s) • Q + s • R; let t := (β + γ) / Δ
    have hu : u ∈ convexHull ℝ S := mem_convexHull_of_segment_mem (subset_convexHull ℝ S hQ)
      (subset_convexHull ℝ S hR) (div_nonneg hγ hβγ_pos.le) ((div_le_one hβγ_pos).mpr (by linarith))
    have hmul1 : Δ * (1 - t) = α := by dsimp [t]; field_simp [hΔ.ne']; linarith
    have hmul2 : Δ * t * (1 - s) = β := by dsimp [t, s]; field_simp [hΔ.ne', hβγ_pos.ne']; ring
    have hmul3 : Δ * t * s = γ := by dsimp [t, s]; field_simp [hΔ.ne', hβγ_pos.ne']
    have hv_eq : (1 - t) • P + t • u = v := by
      apply (smul_right_inj hΔ.ne').mp; dsimp [u]
      rw [smul_add, smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
        hmul1, hmul2, hmul3, ← add_assoc, hcomb]
    rw [← hv_eq]
    exact mem_convexHull_of_segment_mem (subset_convexHull ℝ S hP) hu
      (div_nonneg hβγ_pos.le hΔ.le) ((div_le_one hΔ).mpr (by linarith))

private theorem mem_convexHull_hexagon {S : Set E} {A B C D Ev F v : E}
    {L₀ H₀ L₁ H₁ L₂ H₂ : ℝ}
    (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S) (hE : Ev ∈ S) (hF : F ∈ S)
    (hA0 : 6 * A.1.ofLp 0 = H₀) (hA1 : 6 * A.1.ofLp 1 = L₁)
    (hB0 : 6 * B.1.ofLp 0 = H₀) (hB1 : 6 * B.1.ofLp 1 = -H₀ - L₂)
    (hC0 : 6 * C.1.ofLp 0 = -H₁ - L₂) (hC1 : 6 * C.1.ofLp 1 = H₁)
    (hD0 : 6 * D.1.ofLp 0 = L₀) (hD1 : 6 * D.1.ofLp 1 = H₁)
    (hE0 : 6 * Ev.1.ofLp 0 = L₀) (hE1 : 6 * Ev.1.ofLp 1 = -L₀ - H₂)
    (hF0 : 6 * F.1.ofLp 0 = -L₁ - H₂) (hF1 : 6 * F.1.ofLp 1 = L₁)
    (hv0l : L₀ ≤ 6 * v.1.ofLp 0) (hv0h : 6 * v.1.ofLp 0 ≤ H₀)
    (hv1l : L₁ ≤ 6 * v.1.ofLp 1) (hv1h : 6 * v.1.ofLp 1 ≤ H₁)
    (hv2l : L₂ ≤ 6 * v.1.ofLp 2) (hv2h : 6 * v.1.ofLp 2 ≤ H₂)
    (hp1 : 0 < -H₀ - L₁ - L₂) (hp2 : 0 < H₀ + H₁ + L₂) (hp3 : 0 < -(L₀ + H₁ + L₂))
    (hp4 : 0 < L₀ + H₁ + H₂) (hp5 : 0 < -(L₀ + L₁ + H₂)) (hp6 : 0 < H₀ + L₁ + H₂)
    (hp7 : 0 < H₁ - L₁) (hp8 : 0 < H₀ - L₀) : v ∈ convexHull ℝ S := by
  have hdet (P Q R : E) : 36 * det2 P Q R =
      (6 * Q.1.ofLp 0 - 6 * P.1.ofLp 0) * (6 * R.1.ofLp 1 - 6 * P.1.ofLp 1) -
      (6 * Q.1.ofLp 1 - 6 * P.1.ofLp 1) * (6 * R.1.ofLp 0 - 6 * P.1.ofLp 0) := by
    dsimp [det2]; ring
  have hvsum : 6 * v.1.ofLp 0 + 6 * v.1.ofLp 1 + 6 * v.1.ofLp 2 = 0 := by linarith [E_sum_coords v]
  have hnn {d a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hd : 36 * d = a * b) : 0 ≤ d := by
    linarith [mul_nonneg ha.le hb]
  have hps {d a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 36 * d = a * b) : 0 < d := by
    linarith [mul_pos ha hb]
  have heAB : 0 ≤ det2 A B v :=
    hnn hp1 (sub_nonneg.mpr hv0h) (by rw [hdet, hA0, hA1, hB0, hB1]; ring)
  have heBC : 0 ≤ det2 B C v := hnn hp2 (sub_nonneg.mpr hv2l)
    (by rw [hdet, hB0, hB1, hC0, hC1]; linear_combination -(H₀ + H₁ + L₂) * hvsum)
  have heCD : 0 ≤ det2 C D v :=
    hnn hp3 (sub_nonneg.mpr hv1h) (by rw [hdet, hC0, hC1, hD0, hD1]; ring)
  have heDE : 0 ≤ det2 D Ev v :=
    hnn hp4 (sub_nonneg.mpr hv0l) (by rw [hdet, hD0, hD1, hE0, hE1]; ring)
  have heEF : 0 ≤ det2 Ev F v := hnn hp5 (sub_nonneg.mpr hv2h)
    (by rw [hdet, hE0, hE1, hF0, hF1]; linear_combination -(L₀ + L₁ + H₂) * hvsum)
  have heFA : 0 ≤ det2 F A v :=
    hnn hp6 (sub_nonneg.mpr hv1l) (by rw [hdet, hF0, hF1, hA0, hA1]; ring)
  have hdABC : 0 < det2 A B C := hps hp2 hp1 (by rw [hdet, hA0, hA1, hB0, hB1, hC0, hC1]; ring)
  have hdACD : 0 < det2 A C D := hps hp3 hp7 (by rw [hdet, hA0, hA1, hC0, hC1, hD0, hD1]; ring)
  have hdADE : 0 < det2 A D Ev := hps hp4 hp8 (by rw [hdet, hA0, hA1, hD0, hD1, hE0, hE1]; ring)
  have hdAEF : 0 < det2 A Ev F := hps hp5 hp6 (by rw [hdet, hA0, hA1, hE0, hE1, hF0, hF1]; ring)
  by_cases hAC : 0 ≤ det2 A C v
  · by_cases hAD : 0 ≤ det2 A D v
    · by_cases hAE : 0 ≤ det2 A Ev v
      · exact mem_convexHull_triangle_of_det2 hA hE hF hdAEF
          (by rw [det2_cyc]; exact heEF) (by rw [det2_cyc, det2_cyc]; exact heFA) hAE
      · exact mem_convexHull_triangle_of_det2 hA hD hE hdADE
          (by rw [det2_cyc]; exact heDE) (by rw [det2_swap23]; linarith) hAD
    · exact mem_convexHull_triangle_of_det2 hA hC hD hdACD
        (by rw [det2_cyc]; exact heCD) (by rw [det2_swap23]; linarith) hAC
  · exact mem_convexHull_triangle_of_det2 hA hB hC hdABC
      (by rw [det2_cyc]; exact heBC) (by rw [det2_swap23]; linarith) heAB

private theorem cornerAlcovesPos_eq_six (n m : ℤ) :
    let L₀ : ℝ := 6 - n - 2 * m - 3 * epsParity n
    let H₀ : ℝ := 2 * (n : ℝ) + m + 2 - epsParity m
    let L₁ : ℝ := -(n : ℝ) - 2 * m + 3 * epsParity n
    let H₁ : ℝ := 2 * (n : ℝ) + m - 4 - epsParity m
    let L₂ : ℝ := -(n : ℝ) - 2 * m - 3 * epsParity n
    let H₂ : ℝ := 2 * (n : ℝ) + m - 4 - epsParity m
    cornerAlcovesPos n m =
      { vecE6 H₀ L₁ (-H₀ - L₁) (by ring), vecE6 H₀ (-H₀ - L₂) L₂ (by ring),
        vecE6 (-H₁ - L₂) H₁ L₂ (by ring), vecE6 L₀ H₁ (-L₀ - H₁) (by ring),
        vecE6 L₀ (-L₀ - H₂) H₂ (by ring), vecE6 (-L₁ - H₂) L₁ H₂ (by ring) } := by
  intro L₀ H₀ L₁ H₁ L₂ H₂
  let A := vecE6 H₀ L₁ (-H₀ - L₁) (by ring); let B := vecE6 H₀ (-H₀ - L₂) L₂ (by ring)
  let C := vecE6 (-H₁ - L₂) H₁ L₂ (by ring); let D := vecE6 L₀ H₁ (-L₀ - H₁) (by ring)
  let Ev := vecE6 L₀ (-L₀ - H₂) H₂ (by ring); let F := vecE6 (-L₁ - H₂) L₁ H₂ (by ring)
  obtain ⟨kn, hkn⟩ := even_add_epsParity n; obtain ⟨kn', hkn'⟩ := even_sub_epsParity n
  obtain ⟨km, hkm⟩ := even_sub_epsParity m
  have hm2 : (epsParity (m - 2) : ℝ) = epsParity m := by exact_mod_cast epsParity_sub_two_mul m 1
  have hnm3 : (epsParity (n + m - 3 + epsParity n) : ℝ) = 1 - epsParity m := by
    exact_mod_cast (by rw [show n + m - 3 + epsParity n = (m - 1) + 2 * (kn - 1) by linarith,
      epsParity_add_two_mul, epsParity_sub_one])
  have hnm1 : (epsParity (n + m - 1 - epsParity n) : ℝ) = 1 - epsParity m := by
    exact_mod_cast (by rw [show n + m - 1 - epsParity n = (m - 1) + 2 * kn' by linarith,
      epsParity_add_two_mul, epsParity_sub_one])
  have hneps0 : (epsParity (n - epsParity n - epsParity m) : ℝ) = epsParity m := by
    exact_mod_cast (by rw [show n - epsParity n - epsParity m = -epsParity m + 2 * kn' by linarith,
      epsParity_add_two_mul, epsParity_neg_epsParity])
  have hneps2 : (epsParity (n - 2 - epsParity n - epsParity m) : ℝ) = epsParity m := by
    rw [show n - 2 - epsParity n - epsParity m = (n - epsParity n - epsParity m) + 2 * (-1) by ring,
      epsParity_add_two_mul]; exact hneps0
  have hp2 : barycenter (coord (3 - n + epsParity n) (n + m - 3 + epsParity n)) = C := by
    refine barycenter_coord_eq_vecE6_of_odd ⟨1 - kn', by linarith⟩ _ _ ?_ ?_ <;>
      · push_cast; simp only [H₁, L₂]; linarith [hnm3]
  have hp3 : barycenter (coord (3 - n - m - epsParity n + epsParity m)
      (n - 2 - epsParity n - epsParity m)) = D := by
    refine barycenter_coord_eq_vecE6_of_odd ⟨1 - kn - km, by linarith⟩ _ _ ?_ ?_ <;>
      · push_cast; simp only [L₀, H₁]; linarith [hneps2]
  have hp5 : barycenter (coord (2 - n - epsParity n) (n + m - 1 - epsParity n)) = F := by
    refine barycenter_coord_eq_vecE6_of_even ⟨1 - kn, by linarith⟩ _ _ ?_ ?_ <;>
      · push_cast; simp only [L₁, H₂]; linarith [hnm1]
  have hp6 : barycenter (coord (2 - n - m - epsParity n + epsParity m)
      (n - epsParity n - epsParity m)) = Ev := by
    refine barycenter_coord_eq_vecE6_of_even ⟨1 - kn - km, by linarith⟩ _ _ ?_ ?_ <;>
      · push_cast; simp only [L₀, H₂]; linarith [hneps0]
  have h14 : (barycenter (coord n m) = A ∧ barycenter (coord (n + 1) (m - 2)) = B) ∨
      (barycenter (coord n m) = B ∧ barycenter (coord (n + 1) (m - 2)) = A) := by
    rcases Int.even_or_odd n with hn | hn
    · have hen : (epsParity n : ℝ) = 0 := by simp [epsParity_def, hn]
      refine Or.inl ⟨barycenter_coord_eq_vecE6_of_even hn m _ (by simp [H₀])
          (by simp [L₁, hen]; ring),
        barycenter_coord_eq_vecE6_of_odd (by obtain ⟨k, rfl⟩ := hn; exact ⟨k, by ring⟩)
          (m - 2) _ ?_ ?_⟩ <;> · push_cast; simp only [H₀, L₂, hen]; linarith [hm2]
    · have hen : (epsParity n : ℝ) = 1 := by simp [epsParity_def, Int.not_even_iff_odd.mpr hn]
      refine Or.inr ⟨barycenter_coord_eq_vecE6_of_odd hn m _ (by simp [H₀])
          (by simp [L₂, hen]; ring),
        barycenter_coord_eq_vecE6_of_even (by obtain ⟨k, rfl⟩ := hn; exact ⟨k + 1, by ring⟩)
          (m - 2) _ ?_ ?_⟩ <;> · push_cast; simp only [H₀, L₁, hen]; linarith [hm2]
  ext v; simp only [cornerAlcovesPos_def, convexCornersPos_def, Set.mem_image, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    Set.mem_insert_iff, Set.mem_singleton_iff, hp2, hp3, hp5, hp6]
  rcases h14 with ⟨h1, h4⟩ | ⟨h1, h4⟩ <;> rw [h1, h4] <;> simp only [eq_comm (b := v)] <;> tauto

private theorem convex_box6 (L₀ H₀ L₁ H₁ L₂ H₂ : ℝ) :
    Convex ℝ (({x : E | L₀ ≤ 6 * x.1.ofLp 0} ∩ {x : E | 6 * x.1.ofLp 0 ≤ H₀}) ∩
      (({x : E | L₁ ≤ 6 * x.1.ofLp 1} ∩ {x : E | 6 * x.1.ofLp 1 ≤ H₁}) ∩
        ({x : E | L₂ ≤ 6 * x.1.ofLp 2} ∩ {x : E | 6 * x.1.ofLp 2 ≤ H₂}))) :=
  ((convex_halfSpace 0 6 L₀).inter (convex_halfSpace_ge 0 H₀)).inter
    (((convex_halfSpace 1 6 L₁).inter (convex_halfSpace_ge 1 H₁)).inter
      ((convex_halfSpace 2 6 L₂).inter (convex_halfSpace_ge 2 H₂)))

/-- Polytope characterization of `convexHull ℝ (cornerAlcovesPos n m)` (`n ≥ 2, m ≥ 1`). -/
theorem mem_convexHull_cornerAlcovesPos_iff {n m : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m) (v : E) :
    v ∈ convexHull ℝ (cornerAlcovesPos n m) ↔
      (6 : ℝ) - n - 2 * m - 3 * epsParity n ≤ 6 * v.1.ofLp 0 ∧
      6 * v.1.ofLp 0 ≤ 2 * (n : ℝ) + m + 2 - epsParity m ∧
      -(n : ℝ) - 2 * m + 3 * epsParity n ≤ 6 * v.1.ofLp 1 ∧
      6 * v.1.ofLp 1 ≤ 2 * (n : ℝ) + m - 4 - epsParity m ∧
      -(n : ℝ) - 2 * m - 3 * epsParity n ≤ 6 * v.1.ofLp 2 ∧
      6 * v.1.ofLp 2 ≤ 2 * (n : ℝ) + m - 4 - epsParity m := by
  set L₀ : ℝ := 6 - n - 2 * m - 3 * epsParity n
  set H₀ : ℝ := 2 * (n : ℝ) + m + 2 - epsParity m
  set L₁ : ℝ := -(n : ℝ) - 2 * m + 3 * epsParity n
  set H₁ : ℝ := 2 * (n : ℝ) + m - 4 - epsParity m
  set L₂ : ℝ := -(n : ℝ) - 2 * m - 3 * epsParity n
  set H₂ : ℝ := 2 * (n : ℝ) + m - 4 - epsParity m
  have hset := cornerAlcovesPos_eq_six n m; dsimp only at hset
  have hnm : (2 : ℝ) ≤ 3 * n - 2 - 2 * epsParity m - 3 * epsParity n ∧
      (2 : ℝ) ≤ 3 * m - 2 + epsParity m := by
    suffices h : 2 ≤ 3 * n - 2 - 2 * epsParity m - 3 * epsParity n ∧
        2 ≤ 3 * m - 2 + epsParity m from ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rcases parity_cases n with ⟨qn, rfl, hen⟩ | ⟨qn, rfl, hen⟩ <;>
      rcases parity_cases m with ⟨qm, rfl, hem⟩ | ⟨qm, rfl, hem⟩ <;> · rw [hen, hem]; omega
  have hep_n := epsParity_bounds n; have hep_m := epsParity_bounds m
  constructor
  · intro hv
    have hmem := convexHull_min (s := cornerAlcovesPos n m)
      (by rw [hset]; rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;>
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, six_mul_vecE6] <;>
            refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;>
            linarith [hnm.1, hnm.2, hep_n.1, hep_n.2, hep_m.1, hep_m.2])
      (convex_box6 L₀ H₀ L₁ H₁ L₂ H₂) hv
    simpa only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc] using hmem
  · rintro ⟨hv0l, hv0h, hv1l, hv1h, hv2l, hv2h⟩
    refine mem_convexHull_hexagon
      (by rw [hset]; exact Or.inl rfl) (by rw [hset]; exact Or.inr (Or.inl rfl))
      (by rw [hset]; exact Or.inr (Or.inr (Or.inl rfl)))
      (by rw [hset]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (by rw [hset]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (by rw [hset]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      (six_mul_vecE6 _).1 (six_mul_vecE6 _).2.1 (six_mul_vecE6 _).1 (six_mul_vecE6 _).2.1
      (six_mul_vecE6 _).1 (six_mul_vecE6 _).2.1 (six_mul_vecE6 _).1 (six_mul_vecE6 _).2.1
      (six_mul_vecE6 _).1 (six_mul_vecE6 _).2.1 (six_mul_vecE6 _).1 (six_mul_vecE6 _).2.1
      hv0l hv0h hv1l hv1h hv2l hv2h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      linarith [hnm.1, hnm.2, hep_n.1, hep_n.2, hep_m.1, hep_m.2]

/-! ### Bridge from linear shadow-box inequalities to convex hulls -/

/-- For `n ≥ 2` and even `i`, `inShadowBoxLinearZero n i j` holds iff the barycenter of
`coordEven i j` lies in `convexHull ℝ (cornerAlcovesZero n)`. -/
theorem inShadowBoxLinearZero_iff_barycenter_mem {n i j : ℤ} (hn : 2 ≤ n) (hi : Even i) :
    inShadowBoxLinearZero n i j ↔
      barycenter (coordEven i j) ∈ convexHull ℝ (cornerAlcovesZero n) := by
  rw [inShadowBoxLinearZero_def, mem_convexHull_cornerAlcovesZero_iff hn]
  have hb := barycenter_coordEven_coords hi j; rw [hb.1, hb.2.1, hb.2.2]
  obtain ⟨qi, rfl⟩ := hi
  rcases parity_cases n with ⟨qn, rfl, hen⟩ | ⟨qn, rfl, hen⟩ <;>
    rcases parity_cases j with ⟨qj, rfl, hej⟩ | ⟨qj, rfl, hej⟩ <;>
    · rw [hen, hej]; norm_cast; omega

/-- For `n ≥ 2`, `m ≥ 1`, and even `i`, `inShadowBoxLinearPos n m i j` holds iff the barycenter of
`coordEven i j` lies in `convexHull ℝ (cornerAlcovesPos n m)`. -/
theorem inShadowBoxLinearPos_iff_barycenter_mem {n m i j : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hi : Even i) :
    inShadowBoxLinearPos n m i j ↔
      barycenter (coordEven i j) ∈ convexHull ℝ (cornerAlcovesPos n m) := by
  rw [inShadowBoxLinearPos_def, mem_convexHull_cornerAlcovesPos_iff hn hm]
  have hb := barycenter_coordEven_coords hi j; rw [hb.1, hb.2.1, hb.2.2]
  obtain ⟨qi, rfl⟩ := hi
  rcases parity_cases n with ⟨qn, rfl, hen⟩ | ⟨qn, rfl, hen⟩ <;>
    rcases parity_cases m with ⟨qm, rfl, hem⟩ | ⟨qm, rfl, hem⟩ <;>
    rcases parity_cases j with ⟨qj, rfl, hej⟩ | ⟨qj, rfl, hej⟩ <;>
    · rw [hen, hem, hej]; norm_cast; omega

/-! ### Main convex hull theorems (`convexlemma`, `convex`) -/

/-- For `n ≥ 2`, `x ∈ Sh (coord n 0)` iff `barycenter x` lies in
`convexHull ℝ (cornerAlcovesZero n)` (`Shadows.tex`, Lemma `convexlemma`). -/
theorem convexlemma {n : ℤ} (hn : 2 ≤ n) (x : W) :
    x ∈ Sh (coord n 0) ↔ barycenter x ∈ convexHull ℝ (cornerAlcovesZero n) := by
  obtain ⟨i, j, hi, rfl⟩ := exists_coordEven x
  exact (mem_Sh_coord_iff_inShadowBoxLinearZero hn hi).trans
    (inShadowBoxLinearZero_iff_barycenter_mem hn hi)

/-- For `n ≥ 2` and `m ≥ 1`, `x ∈ Sh (coord n m)` iff `barycenter x` lies in
`convexHull ℝ (cornerAlcovesPos n m)` (`Shadows.tex`, Proposition `convex`). -/
theorem convex {n m : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m) (x : W) :
    x ∈ Sh (coord n m) ↔ barycenter x ∈ convexHull ℝ (cornerAlcovesPos n m) := by
  obtain ⟨i, j, hi, rfl⟩ := exists_coordEven x
  exact (mem_Sh_coord_iff_inShadowBoxLinearPos hn hm hi).trans
    (inShadowBoxLinearPos_iff_barycenter_mem hn hm hi)

/-- Every corner alcove in `convexCornersZero n` lies in `Sh (coord n 0)` for `n ≥ 2`. -/
theorem coord_mem_Sh_of_mem_convexCornersZero {n : ℤ} (hn : 2 ≤ n) {p : ℤ × ℤ}
    (hp : p ∈ convexCornersZero n) : coord p.1 p.2 ∈ Sh (coord n 0) :=
  (convexlemma hn (coord p.1 p.2)).mpr (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)

/-- Every corner alcove in `convexCornersPos n m` lies in `Sh (coord n m)` (`n ≥ 2, m ≥ 1`). -/
theorem coord_mem_Sh_of_mem_convexCornersPos {n m : ℤ} (hn : 2 ≤ n) (hm : 1 ≤ m) {p : ℤ × ℤ}
    (hp : p ∈ convexCornersPos n m) : coord p.1 p.2 ∈ Sh (coord n m) :=
  (convex hn hm (coord p.1 p.2)).mpr (subset_convexHull ℝ _ ⟨p, hp, rfl⟩)

end Papers.arxiv_2607_21054
