module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wei Chao, Zixuan Xu, Dmitrii Zakharov,
   "Asymptotically sharp bounds for affine subspace statistics in $\mathbb F_2^n$",
   arXiv:2607.25920, https://arxiv.org/abs/2607.25920. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_25920.Defs
public import Papers.arxiv_2607_25920.FourierBlocking
public import Mathlib.LinearAlgebra.Dual.Lemmas

import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Nat.PadicValNat

/-!
# Local Bad Density, Nice Subspaces, and Extension Families

This module formalizes the local bad density $\rho_F$ on $(d+1)$-flats, its averaging and
translation reduction to a $(d+1)$-dimensional linear subspace $W$, the hyperplane pairing and
Fourier support bounds on $W$, the definition of $a$-nice subspaces $L \le \widehat{W}$, the
extension family $\mathcal{Q}_L$ of affine $d$-flats meeting $W$ in a coset of $L^\perp$, the
exact count $|\mathcal{Q}_L| = 2^{a^2}$, the unequal-coset intersection property, and the
forced-bad lower bound showing that at least $2^{a^2 - a + 1}$ flats in $\mathcal{Q}_L$ are bad
whenever $L$ is nice.

## Main declarations

- `Papers.arxiv_2607_25920.rhoFlat`: local bad density $\rho_F$ of $d$-flats inside $F$.
- `Papers.arxiv_2607_25920.one_sub_lambdaStarA_eq_avg_rhoFlat`,
  `Papers.arxiv_2607_25920.exists_affSet_rhoFlat_le`: averaging identity and existence of a
  $(d+1)$-flat $W_0$ with $\rho_{W_0} \le 1 - \lambda^*(n, d, s, A)$.
- `Papers.arxiv_2607_25920.translate_to_linear_subspace`: translation invariance reducing an
  affine $(d+1)$-flat $W_0$ to a linear subspace $W_0.\mathrm{direction}$ while preserving
  $\lambda^*(n, d, s, \cdot)$ and $\rho_{\cdot}$.
- `Papers.arxiv_2607_25920.ncard_S_eq_two_mul_of_rhoFlat_lt`,
  `Papers.arxiv_2607_25920.fourierTransform_indicator_eq_sub`,
  `Papers.arxiv_2607_25920.rhoFlat_linear_eq_fourierSupp`,
  `Papers.arxiv_2607_25920.fourierSupp_card_bounds`: hyperplane pairing, exact size $|S| = 2s$,
  Fourier formula for $\rho_W$, and two-sided support bounds $2^{d-k} \le |T| \le 2^{d+1-k}$.
- `Papers.arxiv_2607_25920.IsNiceSubspace`: $a$-dimensional nice subspaces $L \le \widehat{W}$.
- `Papers.arxiv_2607_25920.extFamily`: extension family $\mathcal{Q}_L$ of affine $d$-flats.
- `Papers.arxiv_2607_25920.extFamily_disjoint`: disjointness of $\mathcal{Q}_L$ across distinct
  subspaces $L$.
- `Papers.arxiv_2607_25920.extFamily_iff_direction`: characterization of $\mathcal{Q}_L$ via
  direction intersection $Q.\mathrm{direction} \cap W = L^\perp$.
- `Papers.arxiv_2607_25920.ncard_extFamily`: $|\mathcal{Q}_L| = 2^{a^2}$.
- `Papers.arxiv_2607_25920.ncard_inter_coset_ne`: unequal intersection sizes on adjacent cosets
  of $L^\perp$ for nice $L$.

## Source correspondence

- `paper-v2.tex` (`arXiv:2607.25920`):
  - Section 3 (`L316-L359`): local bad density $\rho_F$, reduction to linear subspace $W$,
    $|S| = 2s$, $\rho_W = (|T| - 1)/(2^{d+1} - 1)$, and $2^{d-k} \le |T| \le 2^{d+1-k}$.
  - Definition (`L364-L366`): nice $a$-dimensional subspaces $L \le \widehat{W}$.
  - Claim (`L370-L378`): $|\mathcal{Q}_L| = 2^{a^2}$.
  - Claim (`L387-L397`, `\eqref{eq:unequal-cosets}`): unequal cosets of $L^\perp$ for nice $L$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25920

/-! ### Part 1: Local Bad Density, Averaging, and Translation Reduction -/

section LocalBadDensity

private lemma finite_affineSubspace (n : ℕ) :
    Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective _ AffineSubspace.coe_injective

private lemma finite_submodule (n : ℕ) :
    Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
  Finite.of_injective _ SetLike.coe_injective

/-- Local bad density $\rho_F$ of $d$-flats inside an affine subspace $F \subseteq \mathbb{F}_2^n$,
normalized by $|\mathrm{Aff}(d + 1, d)|$. -/
noncomputable def rhoFlat (n d s : ℕ) (A : Set (Fin n → ZMod 2))
    (F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  ({Q ∈ affSet n d | Q ≤ F ∧ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}.ncard : ℝ) /
    ((affSet (d + 1) d).ncard : ℝ)

/-- Definitional unfolding of `rhoFlat`. -/
lemma rhoFlat_def (n d s : ℕ) (A : Set (Fin n → ZMod 2))
    (F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    rhoFlat n d s A F =
      ({Q ∈ affSet n d | Q ≤ F ∧ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}.ncard : ℝ) /
        ((affSet (d + 1) d).ncard : ℝ) := by
  unfold rhoFlat
  rfl

/-- `rhoFlat` is always nonnegative. -/
lemma rhoFlat_nonneg (n d s : ℕ) (A : Set (Fin n → ZMod 2))
    (F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    0 ≤ rhoFlat n d s A F := by
  rw [rhoFlat_def]
  positivity

/-- Global bad flat density $1 - \lambda^*(n, d, s, A)$ expressed as the fraction of $d$-flats
whose intersection with $A$ does not have cardinality $s$ (for $d \le n$). -/
theorem one_sub_lambdaStarA_eq_bad_frac {n d s : ℕ} (hdn : d ≤ n)
    (A : Set (Fin n → ZMod 2)) :
    1 - lambdaStarA n d s A =
      ({Q ∈ affSet n d | ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}.ncard : ℝ) /
        ((affSet n d).ncard : ℝ) := by
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  have hpos : (0 : ℝ) < ((affSet n d).ncard : ℝ) := by
    exact_mod_cast ncard_affSet_pos hdn
  let G := {Q ∈ affSet n d | ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard = s}
  let B := {Q ∈ affSet n d | ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}
  have hunion : G ∪ B = affSet n d := by
    ext Q
    simp only [Set.mem_union, Set.mem_ofPred_eq, G, B]
    by_cases h : ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard = s <;> tauto
  have hdisj : Disjoint G B := by
    rw [Set.disjoint_left]
    intro Q hG hB
    exact hB.2 hG.2
  have hsum : G.ncard + B.ncard = (affSet n d).ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite G) (Set.toFinite B), hunion]
  rw [lambdaStarA_def]
  change 1 - (G.ncard : ℝ) / ((affSet n d).ncard : ℝ) = (B.ncard : ℝ) / ((affSet n d).ncard : ℝ)
  rw [one_sub_div hpos.ne']
  congr 1
  have hsumR : (G.ncard : ℝ) + (B.ncard : ℝ) = ((affSet n d).ncard : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- The global bad flat density $1 - \lambda^*(n, d, s, A)$ equals the average of `rhoFlat` over
all affine $(d + 1)$-flats in $\mathbb{F}_2^n$ (for $d + 1 \le n$). -/
theorem one_sub_lambdaStarA_eq_avg_rhoFlat {n d s : ℕ} (hdn : d + 1 ≤ n)
    (A : Set (Fin n → ZMod 2)) :
    1 - lambdaStarA n d s A =
      (∑ F ∈ (finite_affSet n (d + 1)).toFinset, rhoFlat n d s A F) /
        ((affSet n (d + 1)).ncard : ℝ) := by
  rw [one_sub_lambdaStarA_eq_bad_frac (Nat.le_of_succ_le hdn) A]
  have havg := density_eq_avg_affSet (Nat.le_succ d) hdn
    (fun Q ↦ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s)
  simpa only [rhoFlat_def] using havg

/-- By averaging, for $d + 1 \le n$ there exists an affine $(d + 1)$-flat $W_0$ whose local bad
density satisfies $\rho_{W_0} \le 1 - \lambda^*(n, d, s, A)$. -/
theorem exists_affSet_rhoFlat_le {n d s : ℕ} (hdn : d + 1 ≤ n)
    (A : Set (Fin n → ZMod 2)) :
    ∃ W₀ ∈ affSet n (d + 1), rhoFlat n d s A W₀ ≤ 1 - lambdaStarA n d s A := by
  classical
  have hpos : 0 < (affSet n (d + 1)).ncard := ncard_affSet_pos hdn
  have hne : (finite_affSet n (d + 1)).toFinset.Nonempty := by
    rw [← Finset.card_pos, ← Set.ncard_eq_toFinset_card _ (finite_affSet n (d + 1))]
    exact hpos
  obtain ⟨W₀, hW₀mem, hmin⟩ :=
    Finset.exists_min_image (finite_affSet n (d + 1)).toFinset (rhoFlat n d s A) hne
  refine ⟨W₀, (Set.Finite.mem_toFinset _).mp hW₀mem, ?_⟩
  rw [one_sub_lambdaStarA_eq_avg_rhoFlat hdn A]
  have hposR : (0 : ℝ) < ((affSet n (d + 1)).ncard : ℝ) := by exact_mod_cast hpos
  rw [le_div_iff₀ hposR]
  calc rhoFlat n d s A W₀ * ((affSet n (d + 1)).ncard : ℝ)
      = ∑ _F ∈ (finite_affSet n (d + 1)).toFinset, rhoFlat n d s A W₀ := by
          rw [Finset.sum_const, nsmul_eq_mul,
            ← Set.ncard_eq_toFinset_card _ (finite_affSet n (d + 1)), mul_comm]
    _ ≤ ∑ F ∈ (finite_affSet n (d + 1)).toFinset, rhoFlat n d s A F :=
          Finset.sum_le_sum fun F hF ↦ hmin F hF

/-- Mapping $A$ and $F$ by any affine equivalence of $\mathbb{F}_2^n$ preserves `rhoFlat`. -/
theorem rhoFlat_image_affineEquiv {n d s : ℕ}
    (e : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
    (A : Set (Fin n → ZMod 2)) (F : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    rhoFlat n d s (e '' A) (F.map e.toAffineMap) = rhoFlat n d s A F := by
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  let ℒ₀ := {Q ∈ affSet n d | Q ≤ F ∧ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}
  let ℒ₁ := {Q ∈ affSet n d |
    Q ≤ F.map e.toAffineMap ∧ ((Q : Set (Fin n → ZMod 2)) ∩ (e '' A)).ncard ≠ s}
  have hmap_symm_map : ∀ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      (H.map e.toAffineMap).map e.symm.toAffineMap = H := by
    intro H
    apply AffineSubspace.coe_injective
    simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap]
    ext x
    simp only [SetLike.mem_coe, Set.mem_image]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hx; subst hy; simpa using hz,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  have hmap_map_symm : ∀ H : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      (H.map e.symm.toAffineMap).map e.toAffineMap = H := by
    intro H
    apply AffineSubspace.coe_injective
    simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap]
    ext x
    simp only [SetLike.mem_coe, Set.mem_image]
    exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by subst hx; subst hy; simpa using hz,
      fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
  have hbij : ℒ₀ ≃ ℒ₁ :=
    { toFun := fun ⟨Q, hQd, hQF, hQA⟩ ↦ ⟨Q.map e.toAffineMap, map_equiv_mem_affSet e hQd,
        AffineSubspace.map_mono e.toAffineMap hQF, by
          rw [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap,
            ← Set.image_inter e.injective, Set.ncard_image_of_injective _ e.injective]
          exact hQA⟩
      invFun := fun ⟨Q, hQd, hQF, hQA⟩ ↦ ⟨Q.map e.symm.toAffineMap,
        map_equiv_mem_affSet e.symm hQd,
        by
          have hle := AffineSubspace.map_mono e.symm.toAffineMap hQF
          rwa [hmap_symm_map F] at hle,
        by
          have himg : (Q.map e.symm.toAffineMap : Set (Fin n → ZMod 2)) ∩ A =
              e.symm '' ((Q : Set (Fin n → ZMod 2)) ∩ (e '' A)) := by
            ext x
            simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap, Set.mem_inter_iff,
              Set.mem_image]
            constructor
            · rintro ⟨⟨y, hyQ, rfl⟩, hyA⟩
              exact ⟨y, ⟨hyQ, ⟨e.symm y, hyA, by simp⟩⟩, rfl⟩
            · rintro ⟨y, ⟨hyQ, z, hzA, rfl⟩, rfl⟩
              exact ⟨⟨e z, hyQ, rfl⟩, by simpa using hzA⟩
          rw [himg, Set.ncard_image_of_injective _ e.symm.injective]
          exact hQA⟩
      left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (hmap_symm_map Q)
      right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext (hmap_map_symm Q) }
  rw [rhoFlat_def, rhoFlat_def]
  congr 1
  rw [← Nat.card_coe_set_eq, Nat.card_congr hbij.symm, Nat.card_coe_set_eq]

/-- Translating an affine $(d + 1)$-flat $W_0$ containing $x_0$ by $-x_0$ sends $W_0$ to the
linear subspace `W₀.direction.toAffineSubspace` while preserving both `lambdaStarA` and
`rhoFlat`. -/
theorem translate_to_linear_subspace {n d s : ℕ} (A : Set (Fin n → ZMod 2))
    {W₀ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} (hW₀ : W₀ ∈ affSet n (d + 1))
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ W₀) :
    let e := AffineEquiv.vaddConst (ZMod 2) (-x₀)
    Module.finrank (ZMod 2) W₀.direction = d + 1 ∧
      W₀.map e.toAffineMap = W₀.direction.toAffineSubspace ∧
      lambdaStarA n d s (e '' A) = lambdaStarA n d s A ∧
      rhoFlat n d s (e '' A) W₀.direction.toAffineSubspace = rhoFlat n d s A W₀ := by
  intro e
  have hdim : Module.finrank (ZMod 2) W₀.direction = d + 1 := (mem_affSet_iff.mp hW₀).2
  have hmap : W₀.map e.toAffineMap = W₀.direction.toAffineSubspace := by
    apply AffineSubspace.coe_injective
    ext y
    simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap,
      AffineEquiv.vaddConst_apply, vadd_eq_add, Set.mem_image, SetLike.mem_coe,
      Submodule.mem_toAffineSubspace, e]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hsub : z -ᵥ x₀ ∈ W₀.direction := AffineSubspace.vsub_mem_direction hz hx₀
      simpa [vsub_eq_sub, sub_eq_add_neg, add_comm] using hsub
    · intro hy
      refine ⟨y + x₀, ?_, by abel⟩
      simpa [vadd_eq_add] using W₀.vadd_mem_of_mem_direction hy hx₀
  refine ⟨hdim, hmap, lambdaStarA_image_affineEquiv e A, ?_⟩
  rw [← hmap]
  exact rhoFlat_image_affineEquiv e A W₀

end LocalBadDensity

/-! ### Part 2: Hyperplane Pairing, $|S| = 2s$, and Fourier Support Bounds -/

section HyperplaneAndFourierBounds

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [left; right] <;> rfl

private lemma zmod2_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  (zmod2_eq_zero_or_one z).resolve_left hz

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> decide

private lemma affSet_d1_d_ncard (d : ℕ) :
    (affSet (d + 1) d).ncard = 2 * (2 ^ (d + 1) - 1) := by
  rw [ncard_affSet, show d + 1 - d = 1 by omega, pow_one]
  have hqb := qBinom_succ_self_mul_sub_one 2 d
  have hqb' : qBinom 2 (d + 1) d = 2 ^ (d + 1) - 1 := by omega
  rw [hqb']

private lemma exists_apply_eq_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {ξ : Module.Dual (ZMod 2) V} (hξ : ξ ≠ 0) : ∃ v : V, ξ v = 1 := by
  have hex : ∃ v : V, ξ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hξ (LinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  exact ⟨v, zmod2_eq_one_of_ne_zero hv⟩

/-- Level-set affine $d$-flat $H_{\xi, b} := \{w \in W : \xi(w) = b\}$ embedded in
$\mathbb{F}_2^n$ for a nonzero functional $\xi \in \widehat{W}$ and $b \in \mathbb{F}_2$. -/
noncomputable def levelFlat {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (ξ : Module.Dual (ZMod 2) W) (hξ : ξ ≠ 0) (b : ZMod 2) :
    AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
  let w₁ : W := (exists_apply_eq_one hξ).choose
  let base : W := if b = 0 then 0 else w₁
  AffineSubspace.mk' (base : Fin n → ZMod 2) ((LinearMap.ker ξ).map W.subtype)

/-- Characterization of points in `levelFlat W ξ hξ b`. -/
lemma mem_levelFlat_iff {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {ξ : Module.Dual (ZMod 2) W} (hξ : ξ ≠ 0) {b : ZMod 2} {x : Fin n → ZMod 2} :
    x ∈ levelFlat W ξ hξ b ↔ ∃ hx : x ∈ W, ξ ⟨x, hx⟩ = b := by
  unfold levelFlat
  dsimp only
  set w₁ : W := (exists_apply_eq_one hξ).choose
  have hw₁ : ξ w₁ = 1 := (exists_apply_eq_one hξ).choose_spec
  set base : W := if b = 0 then 0 else w₁
  have hbase : ξ base = b := by
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp [base]
    · simp [base, hw₁, show (1 : ZMod 2) ≠ 0 by decide]
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, hux⟩
    have hux' : (u : Fin n → ZMod 2) = x - (base : Fin n → ZMod 2) := hux
    have hx_eq : x = (u : Fin n → ZMod 2) + (base : Fin n → ZMod 2) :=
      eq_add_of_sub_eq hux'.symm
    have hxW : x ∈ W := hx_eq ▸ W.add_mem u.2 base.2
    refine ⟨hxW, ?_⟩
    have hsubW : (⟨x, hxW⟩ : W) = u + base := by
      ext i
      exact congr_fun hx_eq i
    rw [hsubW, map_add, LinearMap.mem_ker.mp hu, zero_add, hbase]
  · rintro ⟨hxW, hξx⟩
    refine ⟨⟨x, hxW⟩ - base, ?_, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hξx, hbase, sub_self]
    · rfl

private lemma levelFlat_mem_affSet_and_le {n d : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    {ξ : Module.Dual (ZMod 2) W} (hξ : ξ ≠ 0) (b : ZMod 2) :
    levelFlat W ξ hξ b ∈ affSet n d ∧ levelFlat W ξ hξ b ≤ W.toAffineSubspace := by
  refine ⟨?_, ?_⟩
  · rw [mem_affSet_iff]
    refine ⟨?_, ?_⟩
    · obtain ⟨w₁, hw₁⟩ := exists_apply_eq_one hξ
      rcases zmod2_eq_zero_or_one b with rfl | rfl
      · exact ⟨0, (mem_levelFlat_iff hξ).mpr ⟨W.zero_mem, map_zero ξ⟩⟩
      · exact ⟨w₁.1, (mem_levelFlat_iff hξ).mpr ⟨w₁.2, hw₁⟩⟩
    · have hdir : (levelFlat W ξ hξ b).direction = (LinearMap.ker ξ).map W.subtype := by
        unfold levelFlat
        exact AffineSubspace.direction_mk' _ _
      rw [hdir,
        (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq.symm]
      have hrk := LinearMap.finrank_range_add_finrank_ker ξ
      have hrng : Module.finrank (ZMod 2) (LinearMap.range ξ) = 1 := by
        have htop : LinearMap.range ξ = ⊤ := by
          rw [eq_top_iff]
          intro z _
          obtain ⟨w₁, hw₁⟩ := exists_apply_eq_one hξ
          rcases zmod2_eq_zero_or_one z with rfl | rfl
          · exact ⟨0, map_zero ξ⟩
          · exact ⟨w₁, hw₁⟩
        rw [htop, finrank_top, Module.finrank_self]
      omega
  · intro x hx
    rw [Submodule.mem_toAffineSubspace]
    exact ((mem_levelFlat_iff hξ).mp hx).1

/-- Bijection between `{ξ : Module.Dual (ZMod 2) W // ξ ≠ 0} × ZMod 2` and the affine $d$-flats
contained in a $(d + 1)$-dimensional linear subspace $W \le \mathbb{F}_2^n$. -/
noncomputable def levelFlatEquiv {n d : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (hWdim : Module.finrank (ZMod 2) W = d + 1) :
    ({ξ : Module.Dual (ZMod 2) W // ξ ≠ 0} × ZMod 2) ≃
      {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2) //
        Q ∈ affSet n d ∧ Q ≤ W.toAffineSubspace} := by
  classical
  refine Equiv.ofBijective
    (fun p ↦ ⟨levelFlat W p.1.1 p.1.2 p.2, levelFlat_mem_affSet_and_le hWdim p.1.2 p.2⟩)
    ⟨?_, ?_⟩
  · rintro ⟨⟨ξ₁, hξ₁⟩, b₁⟩ ⟨⟨ξ₂, hξ₂⟩, b₂⟩ heq
    have hset : ∀ w : W, ξ₁ w = b₁ ↔ ξ₂ w = b₂ := by
      intro w
      have h1 := @mem_levelFlat_iff n W ξ₁ hξ₁ b₁ (w : Fin n → ZMod 2)
      have h2 := @mem_levelFlat_iff n W ξ₂ hξ₂ b₂ (w : Fin n → ZMod 2)
      have hmem : ((w : Fin n → ZMod 2) ∈ levelFlat W ξ₁ hξ₁ b₁) ↔
          ((w : Fin n → ZMod 2) ∈ levelFlat W ξ₂ hξ₂ b₂) := by
        rw [Subtype.mk.inj heq]
      rw [h1, h2] at hmem
      exact ⟨fun h ↦ (hmem.mp ⟨w.2, h⟩).2, fun h ↦ (hmem.mpr ⟨w.2, h⟩).2⟩
    have hb : b₁ = b₂ := by
      by_contra hne
      rcases zmod2_eq_zero_or_one b₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b₂ with rfl | rfl
      · exact hne rfl
      · have := (hset 0).mp (map_zero ξ₁)
        rw [map_zero] at this
        exact absurd this.symm (by decide)
      · have := (hset 0).mpr (map_zero ξ₂)
        rw [map_zero] at this
        exact absurd this.symm (by decide)
      · exact hne rfl
    subst hb
    have hker : LinearMap.ker ξ₁ = LinearMap.ker ξ₂ := by
      ext u
      simp only [LinearMap.mem_ker]
      rcases zmod2_eq_zero_or_one b₁ with rfl | rfl
      · exact hset u
      · constructor
        · intro hu1
          by_contra hu2
          have h1 := zmod2_eq_one_of_ne_zero hu2
          have := (hset u).mpr h1
          rw [hu1] at this
          exact absurd this (by decide)
        · intro hu2
          by_contra hu1
          have h1 := zmod2_eq_one_of_ne_zero hu1
          have := (hset u).mp h1
          rw [hu2] at this
          exact absurd this (by decide)
    have hξ_eq : ξ₁ = ξ₂ := by
      ext w
      rcases zmod2_eq_zero_or_one (ξ₁ w) with h0 | h1
      · have hw2 : w ∈ LinearMap.ker ξ₂ := hker ▸ LinearMap.mem_ker.mpr h0
        rw [h0, LinearMap.mem_ker.mp hw2]
      · obtain ⟨w₀, hw₀⟩ := exists_apply_eq_one hξ₁
        have hdiff : w - w₀ ∈ LinearMap.ker ξ₁ := by
          rw [LinearMap.mem_ker, map_sub, h1, hw₀, sub_self]
        have hdiff2 : ξ₂ w - ξ₂ w₀ = 0 := by
          rw [← map_sub]
          exact LinearMap.mem_ker.mp (hker ▸ hdiff)
        have hw₀_not : w₀ ∉ LinearMap.ker ξ₂ := by
          rw [← hker, LinearMap.mem_ker, hw₀]
          decide
        have hw₀2 : ξ₂ w₀ = 1 := zmod2_eq_one_of_ne_zero hw₀_not
        rw [h1, sub_eq_zero.mp hdiff2, hw₀2]
    exact Prod.ext (Subtype.ext hξ_eq) rfl
  · rintro ⟨Q, hQd, hQW⟩
    obtain ⟨x₀, hx₀Q⟩ := (mem_affSet_iff.mp hQd).1
    have hx₀W : x₀ ∈ W := Submodule.mem_toAffineSubspace.mp (hQW hx₀Q)
    let U : Submodule (ZMod 2) W := Q.direction.comap W.subtype
    have hdir_le : Q.direction ≤ W := by
      have h := AffineSubspace.direction_le hQW
      rwa [Submodule.toAffineSubspace_direction] at h
    have hmapU : U.map W.subtype = Q.direction := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_of_le_right hdir_le
    have hUdim : Module.finrank (ZMod 2) U = d := by
      have hinj := (Submodule.equivMapOfInjective W.subtype W.injective_subtype U).finrank_eq
      rw [hmapU, (mem_affSet_iff.mp hQd).2] at hinj
      exact hinj
    have hann_dim : Module.finrank (ZMod 2) U.dualAnnihilator = 1 := by
      have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
      omega
    have hex_ξ : ∃ ξ ∈ U.dualAnnihilator, ξ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hbot : U.dualAnnihilator = ⊥ := by
        rw [eq_bot_iff]
        intro ξ hξ
        rw [Submodule.mem_bot]
        exact hall ξ hξ
      rw [hbot, finrank_bot] at hann_dim
      omega
    obtain ⟨ξ, hξU, hξ0⟩ := hex_ξ
    let b : ZMod 2 := ξ ⟨x₀, hx₀W⟩
    refine ⟨(⟨ξ, hξ0⟩, b), Subtype.ext <| AffineSubspace.coe_injective ?_⟩
    have hkerU : LinearMap.ker ξ = U := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · refine fun w hw ↦ ?_
        by_contra hwU
        have hspan : Submodule.span (ZMod 2) {ξ} = U.dualAnnihilator := by
          refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
          · rw [Submodule.span_singleton_le_iff_mem]
            exact hξU
          · rw [finrank_span_singleton hξ0, hann_dim]
        have hall0 : ∀ η ∈ U.dualAnnihilator, η w = 0 := by
          intro η hη
          rw [← hspan, Submodule.mem_span_singleton] at hη
          obtain ⟨c, rfl⟩ := hη
          simp [LinearMap.mem_ker.mp hw]
        exact hwU ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U w).mp hall0)
      · have hrk := LinearMap.finrank_range_add_finrank_ker ξ
        have hrng : Module.finrank (ZMod 2) (LinearMap.range ξ) = 1 := by
          have htop : LinearMap.range ξ = ⊤ := by
            rw [eq_top_iff]
            intro z _
            obtain ⟨w₁, hw₁⟩ := exists_apply_eq_one hξ0
            rcases zmod2_eq_zero_or_one z with rfl | rfl
            · exact ⟨0, map_zero ξ⟩
            · exact ⟨w₁, hw₁⟩
          rw [htop, finrank_top, Module.finrank_self]
        omega
    ext y
    simp only [SetLike.mem_coe, mem_levelFlat_iff hξ0]
    constructor
    · rintro ⟨hyW, hξy⟩
      have hdiff : (⟨y, hyW⟩ : W) - ⟨x₀, hx₀W⟩ ∈ U := by
        rw [← hkerU, LinearMap.mem_ker, map_sub, hξy, sub_self]
      have hdiffQ : y -ᵥ x₀ ∈ Q.direction := by
        rw [← hmapU, Submodule.mem_map]
        exact ⟨⟨y, hyW⟩ - ⟨x₀, hx₀W⟩, hdiff, rfl⟩
      simpa using Q.vadd_mem_of_mem_direction hdiffQ hx₀Q
    · intro hyQ
      have hyW : y ∈ W := Submodule.mem_toAffineSubspace.mp (hQW hyQ)
      refine ⟨hyW, ?_⟩
      have hsub : y -ᵥ x₀ ∈ Q.direction := AffineSubspace.vsub_mem_direction hyQ hx₀Q
      have hsubU : (⟨y, hyW⟩ : W) - ⟨x₀, hx₀W⟩ ∈ U := by
        change y - x₀ ∈ Q.direction
        exact hsub
      have h0 : ξ (⟨y, hyW⟩ - ⟨x₀, hx₀W⟩) = 0 := (Submodule.mem_dualAnnihilator ξ).mp hξU _ hsubU
      rw [map_sub, sub_eq_zero] at h0
      exact h0

private lemma ncard_levelFlat_inter_A {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (A : Set (Fin n → ZMod 2))
    {ξ : Module.Dual (ZMod 2) W} (hξ : ξ ≠ 0) (b : ZMod 2) :
    ((levelFlat W ξ hξ b : Set (Fin n → ZMod 2)) ∩ A).ncard =
      {w : W | (w : Fin n → ZMod 2) ∈ A ∧ ξ w = b}.ncard := by
  let S₀ := (levelFlat W ξ hξ b : Set (Fin n → ZMod 2)) ∩ A
  let S₁ := {w : W | (w : Fin n → ZMod 2) ∈ A ∧ ξ w = b}
  have hbij : S₁ ≃ S₀ :=
    { toFun := fun ⟨w, hwA, hξw⟩ ↦ ⟨w.1, (mem_levelFlat_iff hξ).mpr ⟨w.2, hξw⟩, hwA⟩
      invFun := fun ⟨x, hxL, hxA⟩ ↦
        let hx := (mem_levelFlat_iff hξ).mp hxL
        ⟨⟨x, hx.1⟩, hxA, hx.2⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext rfl
      right_inv := fun ⟨x, _⟩ ↦ Subtype.ext rfl }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr hbij.symm

private lemma ncard_S_partition_by_dual {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] (S : Set W) (ξ : Module.Dual (ZMod 2) W) :
    S.ncard = {w ∈ S | ξ w = 0}.ncard + {w ∈ S | ξ w = 1}.ncard := by
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have hunion : {w ∈ S | ξ w = 0} ∪ {w ∈ S | ξ w = 1} = S := by
    ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases zmod2_eq_zero_or_one (ξ w) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hdisj : Disjoint {w ∈ S | ξ w = 0} {w ∈ S | ξ w = 1} := by
    rw [Set.disjoint_left]
    intro w h0 h1
    have heq : (0 : ZMod 2) = 1 := h0.2.symm.trans h1.2
    exact absurd heq (by decide)
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]

private lemma card_dual_nonzero {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] :
    Nat.card {ξ : Module.Dual (ZMod 2) W // ξ ≠ 0} =
      2 ^ Module.finrank (ZMod 2) W - 1 := by
  have : Finite (Module.Dual (ZMod 2) W) := Module.finite_of_finite (ZMod 2)
  have htot : Nat.card (Module.Dual (ZMod 2) W) = 2 ^ Module.finrank (ZMod 2) W := by
    have h := AffineSubspace.natCard_eq_pow_finrank_direction
      (s := (⊤ : AffineSubspace (ZMod 2) (Module.Dual (ZMod 2) W)))
      ⟨0, AffineSubspace.mem_top _ _ _⟩
    rw [AffineSubspace.direction_top, finrank_top, Subspace.dual_finrank_eq,
      Nat.card_zmod] at h
    simpa using h
  let D : Set (Module.Dual (ZMod 2) W) := {ξ | ξ ≠ 0}
  change Nat.card D = 2 ^ Module.finrank (ZMod 2) W - 1
  rw [Nat.card_coe_set_eq]
  have hcompl : D = Set.univ \ {0} := by
    ext ξ
    simp [D]
  rw [hcompl, Set.ncard_sdiff (Set.subset_univ {0}) (Set.finite_singleton 0),
    Set.ncard_univ, Set.ncard_singleton, htot]

/-- If the local bad density on a $(d + 1)$-dimensional linear subspace $W \le \mathbb{F}_2^n$ is
strictly less than $1 / 2$, then $|W \cap A| = 2s$. -/
theorem ncard_S_eq_two_mul_of_rhoFlat_lt {n d s : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    {A : Set (Fin n → ZMod 2)} (hrho : rhoFlat n d s A W.toAffineSubspace < 1 / 2) :
    {w : W | (w : Fin n → ZMod 2) ∈ A}.ncard = 2 * s := by
  classical
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  have : Finite (Module.Dual (ZMod 2) W) := Module.finite_of_finite (ZMod 2)
  let S : Set W := {w : W | (w : Fin n → ZMod 2) ∈ A}
  by_contra hne
  let e := levelFlatEquiv W hWdim
  let Bad := {Q ∈ affSet n d |
    Q ≤ W.toAffineSubspace ∧ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}
  let f : {ξ : Module.Dual (ZMod 2) W // ξ ≠ 0} → Bad := fun ξ ↦
    if h0 : ((levelFlat W ξ.1 ξ.2 0 : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s then
      ⟨levelFlat W ξ.1 ξ.2 0, (levelFlat_mem_affSet_and_le hWdim ξ.2 0).1,
        (levelFlat_mem_affSet_and_le hWdim ξ.2 0).2, h0⟩
    else
      ⟨levelFlat W ξ.1 ξ.2 1, (levelFlat_mem_affSet_and_le hWdim ξ.2 1).1,
        (levelFlat_mem_affSet_and_le hWdim ξ.2 1).2, by
          push Not at h0
          intro h1
          rw [ncard_levelFlat_inter_A] at h0 h1
          have hsum := ncard_S_partition_by_dual S ξ.1
          change {w : W | (w : Fin n → ZMod 2) ∈ A}.ncard =
            {w : W | (w : Fin n → ZMod 2) ∈ A ∧ ξ.1 w = 0}.ncard +
            {w : W | (w : Fin n → ZMod 2) ∈ A ∧ ξ.1 w = 1}.ncard at hsum
          rw [h0, h1] at hsum
          exact hne (by omega)⟩
  have hinj : Function.Injective f := by
    intro ξ₁ ξ₂ hf
    have hval : (f ξ₁).1 = (f ξ₂).1 := congr_arg Subtype.val hf
    let b₁ : ZMod 2 :=
      if ((levelFlat W ξ₁.1 ξ₁.2 0 : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s then 0 else 1
    let b₂ : ZMod 2 :=
      if ((levelFlat W ξ₂.1 ξ₂.2 0 : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s then 0 else 1
    have hf1 : (f ξ₁).1 = (e (ξ₁, b₁)).1 := by
      dsimp [f, b₁, e, levelFlatEquiv]
      split_ifs <;> rfl
    have hf2 : (f ξ₂).1 = (e (ξ₂, b₂)).1 := by
      dsimp [f, b₂, e, levelFlatEquiv]
      split_ifs <;> rfl
    rw [hf1, hf2] at hval
    have heq := e.injective (Subtype.ext hval)
    exact congr_arg Prod.fst heq
  have hle : Nat.card {ξ : Module.Dual (ZMod 2) W // ξ ≠ 0} ≤ Bad.ncard := by
    rw [← Nat.card_coe_set_eq Bad]
    exact Nat.card_le_card_of_injective f hinj
  rw [card_dual_nonzero, hWdim] at hle
  have hpos2 : 1 < 2 ^ (d + 1) := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hden : (affSet (d + 1) d).ncard = 2 * (2 ^ (d + 1) - 1) := affSet_d1_d_ncard d
  have hge_half : (1 : ℝ) / 2 ≤ rhoFlat n d s A W.toAffineSubspace := by
    rw [rhoFlat_def, show {Q ∈ affSet n d |
      Q ≤ W.toAffineSubspace ∧ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s} = Bad from rfl, hden]
    have hden_pos : (0 : ℝ) < ((2 * (2 ^ (d + 1) - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * (2 ^ (d + 1) - 1))
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have hleR : ((2 ^ (d + 1) - 1 : ℕ) : ℝ) ≤ (Bad.ncard : ℝ) := by exact_mod_cast hle
    push_cast at hleR ⊢
    linarith
  linarith

/-- For any subset $S \subseteq W$ and functional $\xi \in \widehat{W}$,
$\widehat{\mathbf{1}_S}(\xi) = |\{w \in S : \xi(w) = 0\}| - |\{w \in S : \xi(w) = 1\}|$. -/
theorem fourierTransform_indicator_eq_sub {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [FiniteDimensional (ZMod 2) W] (S : Set W) (ξ : Module.Dual (ZMod 2) W) :
    fourierTransform (S.indicator (fun _ ↦ (1 : ℝ))) ξ =
      ({w ∈ S | ξ w = 0}.ncard : ℝ) - ({w ∈ S | ξ w = 1}.ncard : ℝ) := by
  classical
  have : Finite W := Module.finite_of_finite (ZMod 2)
  let _ := Fintype.ofFinite W
  rw [fourierTransform_eq_sum]
  let S₀ : Finset W := (Set.toFinite {w ∈ S | ξ w = 0}).toFinset
  let S₁ : Finset W := (Set.toFinite {w ∈ S | ξ w = 1}).toFinset
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro w h0 h1
    rw [Set.Finite.mem_toFinset] at h0 h1
    have heq : (0 : ZMod 2) = 1 := h0.2.symm.trans h1.2
    exact absurd heq (by decide)
  have hsupp : ∑ x : W, S.indicator (fun _ ↦ (1 : ℝ)) x * signZMod2 (ξ x) =
      ∑ x ∈ S₀ ∪ S₁, S.indicator (fun _ ↦ (1 : ℝ)) x * signZMod2 (ξ x) := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro x _ hx
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hx
    push Not at hx
    have hxS : x ∉ S := by
      intro hm
      rcases zmod2_eq_zero_or_one (ξ x) with h0 | h1
      · exact hx.1 ⟨hm, h0⟩
      · exact hx.2 ⟨hm, h1⟩
    simp [Set.indicator_of_notMem hxS]
  rw [hsupp, Finset.sum_union hdisj]
  have hsum0 : ∑ x ∈ S₀, S.indicator (fun _ ↦ (1 : ℝ)) x * signZMod2 (ξ x) =
      ({w ∈ S | ξ w = 0}.ncard : ℝ) := by
    have ht : ∀ x ∈ S₀, S.indicator (fun _ ↦ (1 : ℝ)) x * signZMod2 (ξ x) = 1 := by
      intro x hx
      have hx' := (Set.Finite.mem_toFinset _).mp hx
      rw [Set.indicator_of_mem hx'.1, hx'.2, signZMod2_zero, mul_one]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card]
  have hsum1 : ∑ x ∈ S₁, S.indicator (fun _ ↦ (1 : ℝ)) x * signZMod2 (ξ x) =
      -({w ∈ S | ξ w = 1}.ncard : ℝ) := by
    have ht : ∀ x ∈ S₁, S.indicator (fun _ ↦ (1 : ℝ)) x * signZMod2 (ξ x) = -1 := by
      intro x hx
      have hx' := (Set.Finite.mem_toFinset _).mp hx
      rw [Set.indicator_of_mem hx'.1, hx'.2, signZMod2_one, mul_neg_one]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_neg_one,
      ← Set.ncard_eq_toFinset_card]
  rw [hsum0, hsum1, sub_eq_add_neg]

/-- When $|W \cap A| = 2s$ and $s > 0$, the local bad density on $W$ equals
$(|\mathrm{supp}(\widehat{\mathbf{1}_S})| - 1) / (2^{d + 1} - 1)$. -/
theorem rhoFlat_linear_eq_fourierSupp {n d s : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    {A : Set (Fin n → ZMod 2)} (hs : 0 < s)
    (hS : {w : W | (w : Fin n → ZMod 2) ∈ A}.ncard = 2 * s) :
    let S : Set W := {w : W | (w : Fin n → ZMod 2) ∈ A}
    let T : Set (Module.Dual (ZMod 2) W) := fourierSupp (S.indicator (fun _ ↦ (1 : ℝ)))
    rhoFlat n d s A W.toAffineSubspace =
      ((T.ncard : ℝ) - 1) / ((2 : ℝ) ^ (d + 1) - 1) := by
  classical
  intro S T
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have : Finite (Module.Dual (ZMod 2) W) := Module.finite_of_finite (ZMod 2)
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  let Bad := {Q ∈ affSet n d |
    Q ≤ W.toAffineSubspace ∧ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s}
  let TnzSet : Set (Module.Dual (ZMod 2) W) := {ξ | ξ ∈ T ∧ ξ ≠ 0}
  let e := levelFlatEquiv W hWdim
  have he_val : ∀ (ξ : {ξ : Module.Dual (ZMod 2) W // ξ ≠ 0}) (b : ZMod 2),
      (e (ξ, b)).1 = levelFlat W ξ.1 ξ.2 b := fun _ _ ↦ rfl
  have hbad_iff : ∀ (ξ : {ξ : Module.Dual (ZMod 2) W // ξ ≠ 0}) (b : ZMod 2),
      ((levelFlat W ξ.1 ξ.2 b : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s ↔ ξ.1 ∈ T := by
    intro ⟨ξ, hξ⟩ b
    rw [ncard_levelFlat_inter_A, show T = fourierSupp (S.indicator (fun _ ↦ (1 : ℝ))) from rfl,
      mem_fourierSupp_iff, fourierTransform_indicator_eq_sub]
    have hsum := ncard_S_partition_by_dual S ξ
    rw [hS] at hsum
    let c₀ := {w ∈ S | ξ w = 0}.ncard
    let c₁ := {w ∈ S | ξ w = 1}.ncard
    change ({w : W | (w : Fin n → ZMod 2) ∈ A ∧ ξ w = b}.ncard ≠ s) ↔
      ((c₀ : ℝ) - (c₁ : ℝ) ≠ 0)
    have hsub_ne : ((c₀ : ℝ) - (c₁ : ℝ) ≠ 0) ↔ c₀ ≠ c₁ := by
      rw [sub_ne_zero]
      exact_mod_cast Iff.rfl
    rw [hsub_ne]
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · change c₀ ≠ s ↔ c₀ ≠ c₁
      omega
    · change c₁ ≠ s ↔ c₀ ≠ c₁
      omega
  have hbij : (TnzSet × ZMod 2) ≃ Bad := by
    refine Equiv.ofBijective
      (fun p ↦ ⟨(e (⟨p.1.1, p.1.2.2⟩, p.2)).1, (e (⟨p.1.1, p.1.2.2⟩, p.2)).2.1,
        (e (⟨p.1.1, p.1.2.2⟩, p.2)).2.2,
        by rw [he_val]; exact (hbad_iff ⟨p.1.1, p.1.2.2⟩ p.2).mpr p.1.2.1⟩)
      ⟨?_, ?_⟩
    · rintro ⟨⟨ξ₁, hT₁, h0₁⟩, b₁⟩ ⟨⟨ξ₂, hT₂, h0₂⟩, b₂⟩ h
      have heq := e.injective (Subtype.ext (Subtype.mk.inj h))
      have h1 : ξ₁ = ξ₂ := congr_arg Subtype.val (congr_arg Prod.fst heq)
      have h2 : b₁ = b₂ := congr_arg Prod.snd heq
      exact Prod.ext (Subtype.ext h1) h2
    · rintro ⟨Q, hQd, hQW, hQbad⟩
      let p := e.symm ⟨Q, hQd, hQW⟩
      have hpQ : (e p).1 = Q := congr_arg Subtype.val (e.apply_symm_apply ⟨Q, hQd, hQW⟩)
      have hpT : p.1.1 ∈ T := by
        rw [← hbad_iff p.1 p.2, ← he_val p.1 p.2, hpQ]
        exact hQbad
      exact ⟨(⟨p.1.1, hpT, p.1.2⟩, p.2), Subtype.ext hpQ⟩
  have hBad_card : Bad.ncard = 2 * TnzSet.ncard := by
    rw [← Nat.card_coe_set_eq Bad, ← Nat.card_congr hbij, Nat.card_prod,
      Nat.card_coe_set_eq TnzSet, Nat.card_zmod, mul_comm]
  have hSne : S.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite S)]
    change 0 < {w : W | (w : Fin n → ZMod 2) ∈ A}.ncard
    omega
  have h0T : (0 : Module.Dual (ZMod 2) W) ∈ T := zero_mem_fourierSupp_indicator hSne
  have hT_card : T.ncard = TnzSet.ncard + 1 := by
    have hset : T = insert 0 TnzSet := by
      ext ξ
      simp only [Set.mem_insert_iff, TnzSet, Set.mem_ofPred_eq]
      by_cases h0 : ξ = 0
      · subst h0
        simp [h0T]
      · simp [h0]
    have hnot : (0 : Module.Dual (ZMod 2) W) ∉ TnzSet := fun h ↦ h.2 rfl
    rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
  rw [rhoFlat_def, show {Q ∈ affSet n d |
    Q ≤ W.toAffineSubspace ∧ ((Q : Set (Fin n → ZMod 2)) ∩ A).ncard ≠ s} = Bad from rfl,
    hBad_card, affSet_d1_d_ncard d, hT_card]
  have hpow_ge : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := by
    calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast [hpow_ge]
  field_simp [sub_ne_zero.mpr hpow_gt.ne']
  ring

/-- When $s = j 2^k$ with odd $j > 0$, $2 \le k \le d$, and $\rho_W < 2^{-k}$, the intersection
$S = W \cap A$ satisfies $|S| = 2s$ and the Fourier support
$T = \mathrm{supp}(\widehat{\mathbf{1}_S})$ satisfies $0 \in T$ and
$2^{d - k} \le |T| \le 2^{d + 1 - k}$. -/
theorem fourierSupp_card_bounds {n d s j k : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    {A : Set (Fin n → ZMod 2)}
    (hs : s = j * 2 ^ k) (hj_pos : 0 < j) (hj_odd : Odd j) (hk2 : 2 ≤ k) (hkd : k ≤ d)
    (hrho : rhoFlat n d s A W.toAffineSubspace < (2 : ℝ) ^ (-(k : ℤ))) :
    let S : Set W := {w : W | (w : Fin n → ZMod 2) ∈ A}
    let T : Set (Module.Dual (ZMod 2) W) := fourierSupp (S.indicator (fun _ ↦ (1 : ℝ)))
    S.ncard = 2 * s ∧ (0 : Module.Dual (ZMod 2) W) ∈ T ∧
      2 ^ (d - k) ≤ T.ncard ∧ T.ncard ≤ 2 ^ (d + 1 - k) := by
  intro S T
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have : Finite (Module.Dual (ZMod 2) W) := Module.finite_of_finite (ZMod 2)
  have h2k_le : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast, one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by ring
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hScard : S.ncard = 2 * s :=
    ncard_S_eq_two_mul_of_rhoFlat_lt hWdim (hrho.trans_le h2k_le)
  have hs_pos : 0 < s := by
    rw [hs]
    exact Nat.mul_pos hj_pos (pow_pos (by norm_num) k)
  have hSne : S.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite S)]
    omega
  have h0T : (0 : Module.Dual (ZMod 2) W) ∈ T := zero_mem_fourierSupp_indicator hSne
  have hpadic : padicValNat 2 S.ncard = k + 1 := by
    have hSmul : S.ncard = 2 ^ (k + 1) * j := by
      rw [hScard, hs]
      ring
    rw [hSmul, Nat.padicValNat_def, multiplicity_base_pow_mul (by norm_num) hj_pos.ne' (k + 1)]
    have hj_not_dvd : ¬ 2 ∣ j := by
      obtain ⟨m, rfl⟩ := hj_odd
      omega
    have hm0 : multiplicity 2 j = 0 := by
      by_contra hne
      have h1 : 1 ≤ multiplicity 2 j := Nat.pos_of_ne_zero hne
      have hdvd := (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hj_pos.ne').mpr h1
      rw [pow_one] at hdvd
      exact hj_not_dvd hdvd
    rw [hm0, zero_add]
  have hlower : 2 ^ (d - k) ≤ T.ncard := by
    have h2adic := two_adic_fourierSupp_card hSne
    rw [hWdim, hpadic, show d + 1 - (k + 1) = d - k by omega] at h2adic
    exact h2adic
  have hupper : T.ncard ≤ 2 ^ (d + 1 - k) := by
    have hform := rhoFlat_linear_eq_fourierSupp hWdim hs_pos hScard
    change rhoFlat n d s A W.toAffineSubspace =
      ((T.ncard : ℝ) - 1) / ((2 : ℝ) ^ (d + 1) - 1) at hform
    rw [hform, zpow_neg, zpow_natCast] at hrho
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := by
        calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
          _ ≤ (2 : ℝ) ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [div_lt_iff₀ hden_pos] at hrho
    have hmul : ((T.ncard : ℝ) - 1) * (2 : ℝ) ^ k < (2 : ℝ) ^ (d + 1) - 1 := by
      have h := mul_lt_mul_of_pos_right hrho h2k_pos
      have hrhs : ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (d + 1) - 1) * (2 : ℝ) ^ k =
          (2 : ℝ) ^ (d + 1) - 1 := by
        field_simp [h2k_pos.ne']
      linarith
    have hpow_split : (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (d + 1 - k) * (2 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ d + 1)]
    have hlt_pow : (T.ncard : ℝ) - 1 < (2 : ℝ) ^ (d + 1 - k) := by
      have h1 : ((T.ncard : ℝ) - 1) * (2 : ℝ) ^ k < (2 : ℝ) ^ (d + 1 - k) * (2 : ℝ) ^ k := by
        linarith [hpow_split]
      exact lt_of_mul_lt_mul_right h1 h2k_pos.le
    have hlt_nat : T.ncard < 2 ^ (d + 1 - k) + 1 := by
      have hR : (T.ncard : ℝ) < ((2 ^ (d + 1 - k) + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hR
    omega
  exact ⟨hScard, h0T, hlower, hupper⟩

end HyperplaneAndFourierBounds

/-! ### Part 3: Nice Subspaces, Extension Families, and Forced Bad Flats -/

section NiceSubspacesAndExtensions

/-- An $a$-dimensional subspace $L \le \widehat{W}$ is *nice* with respect to $T \subseteq
\widehat{W}$ if $L \cap T = \{0, \gamma\}$ for some nonzero $\gamma \in T$. -/
def IsNiceSubspace {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (a : ℕ) (T : Set (Module.Dual (ZMod 2) W))
    (L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) : Prop :=
  Module.finrank (ZMod 2) L = a ∧
    ∃ γ ∈ T, γ ≠ 0 ∧ (L : Set (Module.Dual (ZMod 2) W)) ∩ T = {0, γ}

/-- Definitional unfolding of `IsNiceSubspace`. -/
lemma isNiceSubspace_def {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (a : ℕ) (T : Set (Module.Dual (ZMod 2) W))
    (L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :
    IsNiceSubspace a T L =
      (Module.finrank (ZMod 2) L = a ∧
        ∃ γ ∈ T, γ ≠ 0 ∧ (L : Set (Module.Dual (ZMod 2) W)) ∩ T = {0, γ}) := by
  unfold IsNiceSubspace
  rfl

/-- Logical equivalence characterization of `IsNiceSubspace`. -/
@[simp, grind =]
lemma isNiceSubspace_iff {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {a : ℕ} {T : Set (Module.Dual (ZMod 2) W)}
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)} :
    IsNiceSubspace a T L ↔
      Module.finrank (ZMod 2) L = a ∧
        ∃ γ ∈ T, γ ≠ 0 ∧ (L : Set (Module.Dual (ZMod 2) W)) ∩ T = {0, γ} := by
  rw [isNiceSubspace_def]

/-- Extension family $\mathcal{Q}_L$ of affine $d$-flats $Q \subseteq \mathbb{F}_2^n$ whose
intersection $Q \cap W$ is a coset of $L^\perp \le W$. -/
def extFamily {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ)
    (L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :
    Set (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :=
  {Q ∈ affSet n d | ∃ x : W,
    (Q : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) =
      (AffineSubspace.mk' (x : Fin n → ZMod 2) (L.dualCoannihilator.map W.subtype) :
        Set (Fin n → ZMod 2))}

/-- Definitional unfolding of `extFamily`. -/
lemma extFamily_def {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ)
    (L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :
    extFamily W d L =
      {Q ∈ affSet n d | ∃ x : W,
        (Q : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) =
          (AffineSubspace.mk' (x : Fin n → ZMod 2) (L.dualCoannihilator.map W.subtype) :
            Set (Fin n → ZMod 2))} := by
  unfold extFamily
  rfl

/-- Membership characterization for `extFamily`. -/
@[simp, grind =]
lemma mem_extFamily_iff {n : ℕ} {W : Submodule (ZMod 2) (Fin n → ZMod 2)} {d : ℕ}
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} :
    Q ∈ extFamily W d L ↔
      Q ∈ affSet n d ∧ ∃ x : W,
        (Q : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) =
          (AffineSubspace.mk' (x : Fin n → ZMod 2) (L.dualCoannihilator.map W.subtype) :
            Set (Fin n → ZMod 2)) := by
  rw [extFamily_def]
  rfl

private lemma extFamily_direction_inf {n : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} {x : W}
    (hx : (Q : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) =
      (AffineSubspace.mk' (x : Fin n → ZMod 2) (L.dualCoannihilator.map W.subtype) :
        Set (Fin n → ZMod 2))) :
    Q.direction ⊓ W = L.dualCoannihilator.map W.subtype := by
  have hx_mem : (x : Fin n → ZMod 2) ∈
      (Q : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) := by
    rw [hx]
    exact AffineSubspace.self_mem_mk' _ _
  have hxQ : (x : Fin n → ZMod 2) ∈ Q := hx_mem.1
  ext v
  simp only [Submodule.mem_inf]
  constructor
  · rintro ⟨hvQ, hvW⟩
    have hyQ : v + (x : Fin n → ZMod 2) ∈ Q :=
      by simpa [vadd_eq_add] using Q.vadd_mem_of_mem_direction hvQ hxQ
    have hyW : v + (x : Fin n → ZMod 2) ∈ W := W.add_mem hvW x.2
    have hy_inter : v + (x : Fin n → ZMod 2) ∈
        (Q : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) := ⟨hyQ, hyW⟩
    rw [hx, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right] at hy_inter
    exact hy_inter
  · intro hvU
    have hy_mk : v + (x : Fin n → ZMod 2) ∈
        AffineSubspace.mk' (x : Fin n → ZMod 2) (L.dualCoannihilator.map W.subtype) := by
      rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right]
      exact hvU
    have hy_inter : v + (x : Fin n → ZMod 2) ∈
        (Q : Set (Fin n → ZMod 2)) ∩ (W : Set (Fin n → ZMod 2)) := by
      rw [hx]
      exact hy_mk
    refine ⟨?_, ?_⟩
    · have hsub := AffineSubspace.vsub_mem_direction hy_inter.1 hxQ
      simpa [vsub_eq_sub, add_sub_cancel_right] using hsub
    · rcases Submodule.mem_map.mp hvU with ⟨u, _, rfl⟩
      exact u.2

/-- Disjointness of extension families: if $Q \in \mathcal{Q}_{L_1}$ and
$Q \in \mathcal{Q}_{L_2}$, then $L_1 = L_2$. -/
theorem extFamily_disjoint {n d : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {L₁ L₂ : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)}
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    (h₁ : Q ∈ extFamily W d L₁) (h₂ : Q ∈ extFamily W d L₂) :
    L₁ = L₂ := by
  obtain ⟨_, x₁, hx₁⟩ := mem_extFamily_iff.mp h₁
  obtain ⟨_, x₂, hx₂⟩ := mem_extFamily_iff.mp h₂
  have hmap : L₁.dualCoannihilator.map W.subtype = L₂.dualCoannihilator.map W.subtype :=
    (extFamily_direction_inf hx₁).symm.trans (extFamily_direction_inf hx₂)
  have hco : L₁.dualCoannihilator = L₂.dualCoannihilator :=
    Submodule.map_injective_of_injective W.injective_subtype hmap
  have h1 : L₁.dualCoannihilator.dualAnnihilator = L₁ :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  have h2 : L₂.dualCoannihilator.dualAnnihilator = L₂ :=
    Subspace.dualCoannihilator_dualAnnihilator_eq
  rw [← h1, ← h2, hco]

/-- Characterization of membership in $\mathcal{Q}_L$ via the direction intersection
$Q.\mathrm{direction} \cap W = L^\perp$. -/
theorem extFamily_iff_direction {n d a : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    (hn : n = d + a) (ha : a ≤ d + 1)
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)} (hLdim : Module.finrank (ZMod 2) L = a)
    {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2)} :
    Q ∈ extFamily W d L ↔
      Q ∈ affSet n d ∧ Q.direction ⊓ W = L.dualCoannihilator.map W.subtype := by
  have hUdim : Module.finrank (ZMod 2) L.dualCoannihilator = d + 1 - a := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq L
    rw [hLdim, hWdim] at h
    omega
  have hUmap_dim : Module.finrank (ZMod 2) (L.dualCoannihilator.map W.subtype) = d + 1 - a := by
    rw [(Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq.symm, hUdim]
  constructor
  · intro hQ
    obtain ⟨hQd, x, hx⟩ := mem_extFamily_iff.mp hQ
    exact ⟨hQd, extFamily_direction_inf hx⟩
  · rintro ⟨hQd, hinf⟩
    rw [mem_extFamily_iff]
    refine ⟨hQd, ?_⟩
    obtain ⟨q₀, hq₀⟩ := (mem_affSet_iff.mp hQd).1
    have hDdim : Module.finrank (ZMod 2) Q.direction = d := (mem_affSet_iff.mp hQd).2
    have hsup_top : Q.direction ⊔ W = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h := Submodule.finrank_sup_add_finrank_inf_eq Q.direction W
      rw [hinf, hUmap_dim, hDdim, hWdim] at h
      rw [Module.finrank_fin_fun]
      omega
    have hmem_sup : q₀ ∈ Q.direction ⊔ W := by
      rw [hsup_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem_sup with ⟨v, hvD, w, hwW, hvw⟩
    let x : W := ⟨w, hwW⟩
    have hxQ : (x : Fin n → ZMod 2) ∈ Q := by
      have hq_eq : (x : Fin n → ZMod 2) = -v + q₀ := by
        change w = -v + q₀
        have hv2 : v + v = 0 := by
          ext i
          exact zmod2_add_self (v i)
        calc w = v + w + v := by rw [add_assoc, add_comm w v, ← add_assoc, hv2, zero_add]
          _ = q₀ + v := by rw [hvw]
          _ = -v + q₀ := by
              have hneg : -v = v := by
                ext i
                exact ZMod.neg_eq_self_mod_two (v i)
              rw [hneg, add_comm]
      rw [hq_eq]
      simpa [vadd_eq_add] using Q.vadd_mem_of_mem_direction (Q.direction.neg_mem hvD) hq₀
    refine ⟨x, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    constructor
    · rintro ⟨hyQ, hyW⟩
      have hsubD : y - (x : Fin n → ZMod 2) ∈ Q.direction :=
        AffineSubspace.vsub_mem_direction hyQ hxQ
      have hsubW : y - (x : Fin n → ZMod 2) ∈ W := W.sub_mem hyW x.2
      rw [← hinf]
      exact ⟨hsubD, hsubW⟩
    · intro hyU
      rw [← hinf] at hyU
      refine ⟨?_, ?_⟩
      · have h := Q.vadd_mem_of_mem_direction hyU.1 hxQ
        simpa [vadd_eq_add, sub_add_cancel] using h
      · have h := W.add_mem hyU.2 x.2
        simpa [sub_add_cancel] using h

/-- For any $a$-dimensional subspace $L \le \widehat{W}$ with $\dim W = d + 1$, $n = d + a$,
and $a \le d + 1$, the extension family $\mathcal{Q}_L$ has exact cardinality $2^{a^2}$. -/
theorem ncard_extFamily {n d a : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (hWdim : Module.finrank (ZMod 2) W = d + 1)
    (hn : n = d + a) (ha : a ≤ d + 1)
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)} (hLdim : Module.finrank (ZMod 2) L = a) :
    (extFamily W d L).ncard = 2 ^ (a ^ 2) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha_pos
  · have hbadW : False := by
      have hle := Submodule.finrank_le W
      rw [hWdim, Module.finrank_fin_fun] at hle
      omega
    exact hbadW.elim
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha_pos
  have : Finite (AffineSubspace (ZMod 2) (Fin n → ZMod 2)) := finite_affineSubspace n
  have : Finite (Submodule (ZMod 2) (Fin n → ZMod 2)) := finite_submodule n
  let U₀ : Submodule (ZMod 2) (Fin n → ZMod 2) := L.dualCoannihilator.map W.subtype
  have hU₀_le_W : U₀ ≤ W := Submodule.map_subtype_le W L.dualCoannihilator
  have hU₀_dim : Module.finrank (ZMod 2) U₀ = d + 1 - a := by
    change Module.finrank (ZMod 2) (L.dualCoannihilator.map W.subtype) = d + 1 - a
    rw [(Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq.symm]
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq L
    rw [hLdim, hWdim] at h
    omega
  let DirSet : Set (Submodule (ZMod 2) (Fin n → ZMod 2)) :=
    {D | Module.finrank (ZMod 2) D = d ∧ D ⊓ W = U₀}
  have hDir_card : DirSet.ncard = 2 ^ (a * (a - 1)) := by
    rw [← Nat.card_coe_set_eq]
    have hd_eq : d = Module.finrank (ZMod 2) U₀ + (a - 1) := by omega
    have hset_eq : DirSet =
        {D : Submodule (ZMod 2) (Fin n → ZMod 2) |
          Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) U₀ + (a - 1) ∧ D ⊓ W = U₀} := by
      ext D
      simp only [DirSet, Set.mem_ofPred_eq, hd_eq]
    rw [hset_eq]
    have hcnt := Submodule.natCard_finrank_eq_add_and_inf_eq (F := ZMod 2)
      (V := Fin n → ZMod 2) W U₀ hU₀_le_W (a - 1)
    have hrhs : qBinom (Nat.card (ZMod 2))
        (Module.finrank (ZMod 2) (Fin n → ZMod 2) - Module.finrank (ZMod 2) W) (a - 1) *
        Nat.card (ZMod 2) ^ ((Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) U₀) * (a - 1)) =
        2 ^ (a * (a - 1)) := by
      rw [Nat.card_zmod, Module.finrank_fin_fun, hWdim, hU₀_dim,
        show n - (d + 1) = a - 1 by omega, qBinom_self, one_mul,
        show d + 1 - (d + 1 - a) = a by omega]
    exact hcnt.trans hrhs
  have hfinE : (extFamily W d L).Finite := Set.toFinite _
  have hfinD : DirSet.Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfinE]
  have hpart : hfinE.toFinset = hfinD.toFinset.biUnion (fun D ↦
      (finite_affSet n d).toFinset.filter (fun Q ↦ Q.direction = D)) := by
    ext Q
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter,
      extFamily_iff_direction hWdim hn ha hLdim, DirSet, Set.mem_ofPred_eq, U₀]
    constructor
    · rintro ⟨hQd, hinf⟩
      exact ⟨Q.direction, ⟨(mem_affSet_iff.mp hQd).2, hinf⟩, hQd, rfl⟩
    · rintro ⟨D, ⟨_, hinf⟩, hQd, rfl⟩
      exact ⟨hQd, hinf⟩
  rw [hpart, Finset.card_biUnion]
  · have hfiber : ∀ D ∈ hfinD.toFinset,
        ((finite_affSet n d).toFinset.filter (fun Q ↦ Q.direction = D)).card = 2 ^ a := by
      intro D hD
      have hD' : D ∈ DirSet := (Set.Finite.mem_toFinset hfinD).mp hD
      have hDgr : D ∈ grSet n d := mem_grSet_iff.mpr hD'.1
      have hset : ((finite_affSet n d).toFinset.filter (fun Q ↦ Q.direction = D)).card =
          {Q : AffineSubspace (ZMod 2) (Fin n → ZMod 2) |
            Q ∈ affSet n d ∧ Q.direction = D}.ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext Q
        simp
      rw [hset, ncard_affSet_direction_eq hDgr, show n - d = a by omega]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ hfinD, hDir_card, ← pow_add]
    congr 1
    cases a with
    | zero => omega
    | succ m =>
      change (m + 1) * m + (m + 1) = (m + 1) ^ 2
      ring
  · intro D₁ _ D₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro Q h₁ h₂
    simp only [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

/-- For a nice $a$-dimensional subspace $L \le \widehat{W}$ with
$L \cap T = \{0, \gamma\}$ ($\gamma \ne 0$), if $w \in W$ satisfies $\gamma(w) = 1$, then for
every $x \in W$ the adjacent cosets $x + L^\perp$ and $x + w + L^\perp$ intersect $A$ in
different numbers of points. -/
theorem ncard_inter_coset_ne {n a : ℕ}
    {W : Submodule (ZMod 2) (Fin n → ZMod 2)} (A : Set (Fin n → ZMod 2))
    {L : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)}
    (hLdim : Module.finrank (ZMod 2) L = a)
    {γ : Module.Dual (ZMod 2) W}
    (hγT : γ ∈ fourierSupp ({w : W | (w : Fin n → ZMod 2) ∈ A}.indicator (fun _ ↦ (1 : ℝ))))
    (hγ0 : γ ≠ 0)
    (hLT : (L : Set (Module.Dual (ZMod 2) W)) ∩
      fourierSupp ({w : W | (w : Fin n → ZMod 2) ∈ A}.indicator (fun _ ↦ (1 : ℝ))) = {0, γ})
    {w : W} (hγw : γ w = 1) (x : W) :
    ((AffineSubspace.mk' (x : Fin n → ZMod 2)
        (L.dualCoannihilator.map W.subtype) : Set (Fin n → ZMod 2)) ∩ A).ncard ≠
      ((AffineSubspace.mk' (((x + w : W) : Fin n → ZMod 2))
        (L.dualCoannihilator.map W.subtype) : Set (Fin n → ZMod 2)) ∩ A).ncard := by
  classical
  have : Finite W := Module.finite_of_finite (ZMod 2)
  have : Finite (Module.Dual (ZMod 2) W) := Module.finite_of_finite (ZMod 2)
  let S : Set W := {y : W | (y : Fin n → ZMod 2) ∈ A}
  let f : W → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  let U : Submodule (ZMod 2) W := L.dualCoannihilator
  have hU_ann : U.dualAnnihilator = L := Subspace.dualCoannihilator_dualAnnihilator_eq
  have hcodim : Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) U = a := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq L
    rw [hLdim] at h
    change Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) L.dualCoannihilator = a
    omega
  have hcoset_formula : ∀ z : W,
      (((AffineSubspace.mk' (z : Fin n → ZMod 2) (U.map W.subtype) :
          Set (Fin n → ZMod 2)) ∩ A).ncard : ℝ) =
        ((2 : ℝ) ^ a)⁻¹ * (fourierTransform f 0 + fourierTransform f γ * signZMod2 (γ z)) := by
    intro z
    have hcos := sum_coset_eq_fourier U f z
    rw [hU_ann, hcodim] at hcos
    let 𝒰 := (Set.Finite.subset (@Set.finite_univ W (Module.finite_of_finite (ZMod 2)))
      (Set.subset_univ (U : Set W))).toFinset
    have hlhs : ∑ u ∈ 𝒰, f (z + u) =
        (((AffineSubspace.mk' (z : Fin n → ZMod 2) (U.map W.subtype) :
          Set (Fin n → ZMod 2)) ∩ A).ncard : ℝ) := by
      have hterm : ∀ u ∈ 𝒰, f (z + u) = if z + u ∈ S then (1 : ℝ) else 0 := by
        intro u _
        by_cases hzu : z + u ∈ S <;> simp [f, hzu]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
      congr 1
      rw [← Set.ncard_coe_finset]
      let C₀ := {u : W | u ∈ U ∧ z + u ∈ S}
      have hC₀ : (↑(𝒰.filter fun x ↦ z + x ∈ S) : Set W) = C₀ := by
        ext u
        simp [𝒰, C₀]
      rw [hC₀]
      let C₁ := (AffineSubspace.mk' (z : Fin n → ZMod 2) (U.map W.subtype) :
        Set (Fin n → ZMod 2)) ∩ A
      have hbij : C₀ ≃ C₁ :=
        { toFun := fun ⟨u, huU, hzuS⟩ ↦ ⟨((z + u : W) : Fin n → ZMod 2),
            by
              rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
              refine Submodule.mem_map.mpr ⟨u, huU, ?_⟩
              ext i
              simp,
            hzuS⟩
          invFun := fun ⟨y, hyMk, hyA⟩ ↦
            have hy_sub : y - (z : Fin n → ZMod 2) ∈ U.map W.subtype := by
              rwa [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub] at hyMk
            have hyW : y ∈ W := by
              rcases Submodule.mem_map.mp hy_sub with ⟨u, _, hu⟩
              have heq : y = (u : Fin n → ZMod 2) + (z : Fin n → ZMod 2) :=
                eq_add_of_sub_eq hu.symm
              exact heq ▸ W.add_mem u.2 z.2
            ⟨⟨y, hyW⟩ - z,
              by
                rcases Submodule.mem_map.mp hy_sub with ⟨u, huU, hu⟩
                have heq : (⟨y, hyW⟩ - z : W) = u := by
                  ext i
                  exact (congr_fun hu i).symm
                exact heq ▸ huU,
              by
                have hadd : z + (⟨y, hyW⟩ - z) = ⟨y, hyW⟩ := add_sub_cancel z _
                rw [hadd]
                exact hyA⟩
          left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (add_sub_cancel_left z u)
          right_inv := fun ⟨y, _⟩ ↦ by
            ext i
            simp }
      rw [← Nat.card_coe_set_eq C₀, Nat.card_congr hbij, Nat.card_coe_set_eq C₁]
    let ℱ := (Set.Finite.subset (@Set.finite_univ (Module.Dual (ZMod 2) W)
      (Module.finite_of_finite (ZMod 2)))
      (Set.subset_univ (L : Set (Module.Dual (ZMod 2) W)))).toFinset
    have hγL : γ ∈ L := by
      have hmem : γ ∈ (L : Set (Module.Dual (ZMod 2) W)) ∩ fourierSupp f := by
        rw [hLT]
        simp
      exact hmem.1
    have hrhs : ∑ ξ ∈ ℱ, fourierTransform f ξ * signZMod2 (ξ z) =
        fourierTransform f 0 + fourierTransform f γ * signZMod2 (γ z) := by
      have hpair : ({0, γ} : Finset (Module.Dual (ZMod 2) W)) ⊆ ℱ := by
        intro ξ hξ
        rw [Finset.mem_insert, Finset.mem_singleton] at hξ
        rw [Set.Finite.mem_toFinset]
        rcases hξ with rfl | rfl
        · exact L.zero_mem
        · exact hγL
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hγ0.symm, LinearMap.zero_apply, signZMod2_zero, mul_one]
      · intro ξ hξ hnot
        rw [Finset.mem_insert, Finset.mem_singleton] at hnot
        push Not at hnot
        have hξL : ξ ∈ L := (Set.Finite.mem_toFinset _).mp hξ
        have hξ_not_T : ξ ∉ fourierSupp f := by
          intro hm
          have hmem : ξ ∈ (L : Set (Module.Dual (ZMod 2) W)) ∩ fourierSupp f := ⟨hξL, hm⟩
          rw [hLT, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h0 | hγ
          · exact hnot.1 h0
          · exact hnot.2 hγ
        have hft0 : fourierTransform f ξ = 0 := by
          by_contra hne
          exact hξ_not_T (mem_fourierSupp_iff.mpr hne)
        rw [hft0, zero_mul]
    rw [← hlhs, hcos, hrhs]
  intro heq
  have heqR :
      (((AffineSubspace.mk' (x : Fin n → ZMod 2)
          (U.map W.subtype) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℝ) =
        (((AffineSubspace.mk' (((x + w : W) : Fin n → ZMod 2))
          (U.map W.subtype) : Set (Fin n → ZMod 2)) ∩ A).ncard : ℝ) :=
    congr_arg Nat.cast heq
  rw [hcoset_formula x, hcoset_formula (x + w)] at heqR
  have h2a_ne : ((2 : ℝ) ^ a)⁻¹ ≠ 0 := by positivity
  have hinner := mul_left_cancel₀ h2a_ne heqR
  rw [map_add, hγw, signZMod2_add, signZMod2_one, mul_neg_one] at hinner
  have hft_ne : fourierTransform f γ ≠ 0 := mem_fourierSupp_iff.mp hγT
  have hsign_ne : signZMod2 (γ x) ≠ 0 := by
    rcases zmod2_eq_zero_or_one (γ x) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hprod_zero : fourierTransform f γ * signZMod2 (γ x) = 0 := by linarith
  exact mul_ne_zero hft_ne hsign_ne hprod_zero

end NiceSubspacesAndExtensions

end Papers.arxiv_2607_25920
