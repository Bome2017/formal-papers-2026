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

public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
import Mathlib.Data.Nat.PadicValNat

/-!
# Boolean Fourier Support and Bose–Burton Blocking Sets over $\mathbb{F}_2$

This module formalizes the unnormalized Fourier transform on finite-dimensional
$\mathbb{F}_2$-vector spaces, the coset Fourier inversion identity, the binary specialization
of the Bose–Burton theorem via `Projectivization.bose_burton_card_le`, and the $2$-adic
Fourier-support lower bound $|\mathrm{supp}(\widehat{\mathbf{1}_S})| \ge 2^{m - \nu_2(|S|)}$.

## Main declarations

- `Papers.arxiv_2607_25920.signZMod2`: multiplicative character $(-1)^z$ for $z \in \mathbb{F}_2$.
- `Papers.arxiv_2607_25920.fourierTransform`: unnormalized Fourier transform
  $\widehat{f}(\xi) := \sum_{x \in H} f(x) (-1)^{\xi(x)}$.
- `Papers.arxiv_2607_25920.fourierSupp`: Fourier support $\{\xi : \widehat{f}(\xi) \ne 0\}$.
- `Papers.arxiv_2607_25920.sum_coset_eq_fourier`: coset Fourier identity
  $\sum_{u \in U} f(x + u) = 2^{-\mathrm{codim}_H U}
  \sum_{\xi \in U^\perp} \widehat{f}(\xi)(-1)^{\xi(x)}$.
- `Papers.arxiv_2607_25920.bose_burton_zmod2`,
  `Papers.arxiv_2607_25920.bose_burton_zmod2_vectors`: Bose–Burton bound in
  $\mathrm{PG}(m - 1, 2)$.
- `Papers.arxiv_2607_25920.two_adic_fourierSupp_card`: $|\mathrm{supp}(\widehat{\mathbf{1}_S})|
  \ge 2^{m - \nu_2(|S|)}$ for nonempty $S \subseteq H$.

## Source correspondence

- `paper-v2.tex` (`arXiv:2607.25920`):
  - Section 2.2 (`L235-L296`): unnormalized Fourier transform (`L240-L243`), coset identity
    `\eqref{eq:coset-fourier}` (`L245-L249`), Theorem `\label{thm:bose-burton}` (`L262-L265`),
    and Lemma `\label{lem:2adic-support}` (`L269-L296`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_25920

open scoped LinearAlgebra.Projectivization

/-! ### Multiplicative Character and Unnormalized Fourier Transform on $\mathbb{F}_2$-Spaces -/

section FourierTransform

/-- The nontrivial multiplicative character $(-1)^z : \mathbb{F}_2 \to \mathbb{R}$. -/
def signZMod2 (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

/-- Definitional unfolding of `signZMod2`. -/
lemma signZMod2_def (z : ZMod 2) : signZMod2 z = if z = 0 then 1 else -1 := by
  unfold signZMod2
  rfl

/-- Evaluation of `signZMod2` at $0$. -/
@[simp, grind =]
lemma signZMod2_zero : signZMod2 0 = 1 := by
  rw [signZMod2_def]
  simp

/-- Evaluation of `signZMod2` at $1$. -/
@[simp, grind =]
lemma signZMod2_one : signZMod2 1 = -1 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [signZMod2_def, h]

/-- `signZMod2` converts addition in $\mathbb{F}_2$ into multiplication in $\mathbb{R}$. -/
lemma signZMod2_add (a b : ZMod 2) :
    signZMod2 (a + b) = signZMod2 a * signZMod2 b := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- `signZMod2` is invariant under negation in $\mathbb{F}_2$. -/
lemma signZMod2_neg (a : ZMod 2) : signZMod2 (-a) = signZMod2 a := by
  rw [ZMod.neg_eq_self_mod_two]

/-- `signZMod2` takes values $\pm 1$, so its square is $1$. -/
@[simp, grind =]
lemma signZMod2_mul_self (a : ZMod 2) : signZMod2 a * signZMod2 a = 1 := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  rcases ha with rfl | rfl <;> simp

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

variable {H : Type*} [AddCommGroup H] [Module (ZMod 2) H] [FiniteDimensional (ZMod 2) H]

private lemma finite_ambient : Finite H :=
  Module.finite_of_finite (ZMod 2)

private lemma finite_dual : Finite (Module.Dual (ZMod 2) H) :=
  Module.finite_of_finite (ZMod 2)

/-- Unnormalized Fourier transform $\widehat{f}(\xi) := \sum_{x \in H} f(x)(-1)^{\xi(x)}$ for
$f : H \to \mathbb{R}$ and $\xi \in \widehat{H}$. -/
noncomputable def fourierTransform (f : H → ℝ) (ξ : Module.Dual (ZMod 2) H) : ℝ :=
  ∑ x ∈ (@Set.finite_univ H (Module.finite_of_finite (ZMod 2))).toFinset,
    f x * signZMod2 (ξ x)

/-- Unfolding of `fourierTransform` as a `Fintype` sum. -/
theorem fourierTransform_eq_sum [Fintype H] (f : H → ℝ) (ξ : Module.Dual (ZMod 2) H) :
    fourierTransform f ξ = ∑ x : H, f x * signZMod2 (ξ x) := by
  unfold fourierTransform
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp

/-- Unnormalized Fourier transform at the zero functional equals the sum of $f$. -/
theorem fourierTransform_zero [Fintype H] (f : H → ℝ) :
    fourierTransform f 0 = ∑ x : H, f x := by
  rw [fourierTransform_eq_sum]
  simp

/-- The Fourier support $\mathrm{supp}(\widehat{f}) := \{\xi \in \widehat{H} :
\widehat{f}(\xi) \ne 0\}$. -/
def fourierSupp (f : H → ℝ) : Set (Module.Dual (ZMod 2) H) :=
  {ξ | fourierTransform f ξ ≠ 0}

/-- Definitional unfolding of `fourierSupp`. -/
lemma fourierSupp_def (f : H → ℝ) :
    fourierSupp f = {ξ : Module.Dual (ZMod 2) H | fourierTransform f ξ ≠ 0} := by
  unfold fourierSupp
  rfl

/-- Membership characterization for `fourierSupp`. -/
@[simp, grind =]
lemma mem_fourierSupp_iff {f : H → ℝ} {ξ : Module.Dual (ZMod 2) H} :
    ξ ∈ fourierSupp f ↔ fourierTransform f ξ ≠ 0 := by
  rw [fourierSupp_def]
  rfl

/-- For the indicator function $\mathbf{1}_S$, $\widehat{\mathbf{1}_S}(0) = |S|$. -/
theorem fourierTransform_indicator_zero (S : Set H) :
    fourierTransform (S.indicator (fun _ ↦ (1 : ℝ))) 0 = (S.ncard : ℝ) := by
  classical
  have : Finite H := finite_ambient
  let _ := Fintype.ofFinite H
  rw [fourierTransform_zero]
  have hsum : ∑ x : H, S.indicator (fun _ ↦ (1 : ℝ)) x =
      ∑ x ∈ (Set.toFinite S).toFinset, (1 : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Set.toFinite S).toFinset)]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx)]
    · intro x _ hx
      rw [Set.indicator_of_notMem (fun h ↦ hx ((Set.Finite.mem_toFinset _).mpr h))]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card]

/-- For a nonempty subset $S \subseteq H$, $0 \in \mathrm{supp}(\widehat{\mathbf{1}_S})$. -/
lemma zero_mem_fourierSupp_indicator {S : Set H} (hS : S.Nonempty) :
    (0 : Module.Dual (ZMod 2) H) ∈ fourierSupp (S.indicator (fun _ ↦ (1 : ℝ))) := by
  rw [mem_fourierSupp_iff, fourierTransform_indicator_zero]
  have : Finite H := finite_ambient
  have hpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hS
  exact Nat.cast_ne_zero.mpr hpos.ne'

private lemma sum_sign_dualAnnihilator (U : Submodule (ZMod 2) H) (y : H) [Decidable (y ∈ U)] :
    ∑ ξ ∈ (Set.Finite.subset (@Set.finite_univ (Module.Dual (ZMod 2) H)
        (Module.finite_of_finite (ZMod 2)))
        (Set.subset_univ (U.dualAnnihilator : Set (Module.Dual (ZMod 2) H)))).toFinset,
        signZMod2 (ξ y) =
      if y ∈ U then ((2 : ℝ) ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) U))
      else 0 := by
  classical
  have : Finite (Module.Dual (ZMod 2) H) := finite_dual
  let ℱ := (Set.Finite.subset (@Set.finite_univ (Module.Dual (ZMod 2) H)
    (Module.finite_of_finite (ZMod 2)))
    (Set.subset_univ (U.dualAnnihilator : Set (Module.Dual (ZMod 2) H)))).toFinset
  by_cases hy : y ∈ U
  · simp only [hy, ↓reduceIte]
    have hconst : ∑ ξ ∈ ℱ, signZMod2 (ξ y) = ∑ _ξ ∈ ℱ, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      have hξ' : ξ ∈ U.dualAnnihilator := (Set.Finite.mem_toFinset _).mp hξ
      have hzero : ξ y = 0 := (Submodule.mem_dualAnnihilator ξ).mp hξ' y hy
      rw [hzero, signZMod2_zero]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card]
    rw [← Nat.card_coe_set_eq]
    change (Nat.card U.dualAnnihilator : ℝ) = _
    have hcard : Nat.card U.dualAnnihilator = 2 ^ Module.finrank (ZMod 2) U.dualAnnihilator := by
      have h := AffineSubspace.natCard_eq_pow_finrank_direction
        (s := U.dualAnnihilator.toAffineSubspace) ⟨0, Submodule.zero_mem _⟩
      rw [Submodule.toAffineSubspace_direction, Nat.card_zmod] at h
      simpa using h
    have hdim : Module.finrank (ZMod 2) U.dualAnnihilator =
        Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) U := by
      have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq U
      omega
    rw [hcard, hdim]
    norm_cast
  · simp only [hy, ↓reduceIte]
    have hex : ∃ ξ₀ ∈ U.dualAnnihilator, ξ₀ y ≠ 0 := by
      have hfa := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U y).not.mpr hy
      push Not at hfa
      exact hfa
    obtain ⟨ξ₀, hξ₀, hξ₀y⟩ := hex
    have hξ₀_one : ξ₀ y = 1 := by
      have h01 : ξ₀ y = 0 ∨ ξ₀ y = 1 := by
        generalize ξ₀ y = z
        fin_cases z <;> [left; right] <;> rfl
      exact h01.resolve_left hξ₀y
    have hshift :
        ∑ ξ ∈ ℱ, signZMod2 (ξ y) = ∑ ξ ∈ ℱ, signZMod2 ((ξ + ξ₀) y) := by
      refine (Finset.sum_bij (fun ξ _ ↦ ξ + ξ₀) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro ξ hξ
        rw [Set.Finite.mem_toFinset] at hξ ⊢
        exact U.dualAnnihilator.add_mem hξ hξ₀
      · intro ξ₁ _ ξ₂ _ h12
        exact add_right_cancel h12
      · intro η hη
        rw [Set.Finite.mem_toFinset] at hη
        refine ⟨η - ξ₀, (Set.Finite.mem_toFinset _).mpr (U.dualAnnihilator.sub_mem hη hξ₀),
          sub_add_cancel η ξ₀⟩
    have hneg : ∑ ξ ∈ ℱ, signZMod2 ((ξ + ξ₀) y) = -∑ ξ ∈ ℱ, signZMod2 (ξ y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      rw [LinearMap.add_apply, hξ₀_one, signZMod2_add, signZMod2_one, mul_neg_one]
    linarith

/-- Coset Fourier inversion identity: for any subspace $U \le H$,
$f : H \to \mathbb{R}$, and $x \in H$,
$\sum_{u \in U} f(x + u) = 2^{-\mathrm{codim}_H U} \sum_{\xi \in U^\perp}
\widehat{f}(\xi)(-1)^{\xi(x)}$. -/
theorem sum_coset_eq_fourier (U : Submodule (ZMod 2) H) (f : H → ℝ) (x : H) :
    ∑ u ∈ (Set.Finite.subset (@Set.finite_univ H (Module.finite_of_finite (ZMod 2)))
        (Set.subset_univ (U : Set H))).toFinset, f (x + u) =
      ((2 : ℝ) ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) U))⁻¹ *
        ∑ ξ ∈ (Set.Finite.subset (@Set.finite_univ (Module.Dual (ZMod 2) H)
            (Module.finite_of_finite (ZMod 2)))
            (Set.subset_univ (U.dualAnnihilator : Set (Module.Dual (ZMod 2) H)))).toFinset,
          fourierTransform f ξ * signZMod2 (ξ x) := by
  classical
  have : Finite H := finite_ambient
  have : Finite (Module.Dual (ZMod 2) H) := finite_dual
  let _ := Fintype.ofFinite H
  let ℱ := (Set.Finite.subset (@Set.finite_univ (Module.Dual (ZMod 2) H)
    (Module.finite_of_finite (ZMod 2)))
    (Set.subset_univ (U.dualAnnihilator : Set (Module.Dual (ZMod 2) H)))).toFinset
  let 𝒰 := (Set.Finite.subset (@Set.finite_univ H (Module.finite_of_finite (ZMod 2)))
    (Set.subset_univ (U : Set H))).toFinset
  have hc : (2 : ℝ) ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) U) ≠ 0 := by
    positivity
  suffices hmul :
      ∑ ξ ∈ ℱ, fourierTransform f ξ * signZMod2 (ξ x) =
        (2 : ℝ) ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) U) *
          ∑ u ∈ 𝒰, f (x + u) by
    rw [hmul, inv_mul_cancel_left₀ hc]
  have h1 :
      ∑ ξ ∈ ℱ, fourierTransform f ξ * signZMod2 (ξ x) =
        ∑ z : H, f z * ∑ ξ ∈ ℱ, signZMod2 (ξ (z - x)) := by
    simp_rw [fourierTransform_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hsign : signZMod2 (ξ z) * signZMod2 (ξ x) = signZMod2 (ξ (z - x)) := by
      rw [← signZMod2_add, map_sub, zmod2_sub_eq_add]
    rw [mul_assoc, hsign]
  have h2 :
      ∑ z : H, f z * ∑ ξ ∈ ℱ, signZMod2 (ξ (z - x)) =
        ∑ z : H, if z - x ∈ U then
          f z * (2 : ℝ) ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) U) else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [sum_sign_dualAnnihilator U (z - x)]
    split_ifs <;> simp
  have h3 :
      (∑ z : H, if z - x ∈ U then
          f z * (2 : ℝ) ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) U) else 0) =
        (2 : ℝ) ^ (Module.finrank (ZMod 2) H - Module.finrank (ZMod 2) U) *
          ∑ u ∈ 𝒰, f (x + u) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun z _ ↦ z - x) ?_ ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      exact (Set.Finite.mem_toFinset _).mpr hz.2
    · intro z₁ _ z₂ _ h12
      exact sub_left_inj.mp h12
    · intro u hu
      rw [Set.Finite.mem_toFinset] at hu
      refine ⟨x + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_left x u⟩
      simpa only [add_sub_cancel_left] using SetLike.mem_coe.mp hu
    · intro z _
      rw [add_sub_cancel, mul_comm]
  rw [h1, h2, h3]

end FourierTransform

/-! ### Bose–Burton Theorem and 2-Adic Fourier Support Bound -/

section BoseBurtonAndSupport

/-- Binary projective Bose–Burton theorem: any blocking set $D \subseteq \mathrm{PG}(m - 1, 2)$
with respect to projective $r$-flats ($r < m$) satisfies $|D| \ge 2^{m - r} - 1$. -/
theorem bose_burton_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {r : ℕ} (hr : r < Module.finrank (ZMod 2) V)
    {D : Set (ℙ (ZMod 2) V)} (hD : Projectivization.IsBlockingSet (r + 1) D) :
    2 ^ (Module.finrank (ZMod 2) V - r) - 1 ≤ D.ncard := by
  have hbb := Projectivization.bose_burton_card_le (K := ZMod 2) (V := V)
    (k := r + 1) (B := D) (Nat.succ_pos r) hr hD
  have hsub : Module.finrank (ZMod 2) V - (r + 1) + 1 = Module.finrank (ZMod 2) V - r := by
    omega
  rw [hsub] at hbb
  have hmul := Projectivization.mul_sub_one_qSum (Nat.card (ZMod 2))
    (Module.finrank (ZMod 2) V - r) (by rw [Nat.card_zmod]; omega)
  rw [Nat.card_zmod] at hmul
  have hq : Projectivization.qSum 2 (Module.finrank (ZMod 2) V - r) =
      2 ^ (Module.finrank (ZMod 2) V - r) - 1 := by
    simpa using hmul
  rw [Nat.card_zmod, hq] at hbb
  exact hbb

/-- Nonzero-vector version of the binary Bose–Burton theorem: if $D \subseteq V \setminus \{0\}$
meets every $(r + 1)$-dimensional linear subspace of $V$ ($r < \dim V$), then
$|D| \ge 2^{\dim V - r} - 1$. -/
theorem bose_burton_zmod2_vectors {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {r : ℕ} (hr : r < Module.finrank (ZMod 2) V)
    {D : Set V} (hD0 : (0 : V) ∉ D)
    (hD : ∀ L : Submodule (ZMod 2) V, Module.finrank (ZMod 2) L = r + 1 → (D ∩ L).Nonempty) :
    2 ^ (Module.finrank (ZMod 2) V - r) - 1 ≤ D.ncard := by
  have : Finite V := Module.finite_of_finite (ZMod 2)
  have : Finite (ℙ (ZMod 2) V) := inferInstance
  let B : Set (ℙ (ZMod 2) V) :=
    {p | ∃ (v : V) (hv : v ≠ 0), v ∈ D ∧ Projectivization.mk (ZMod 2) v hv = p}
  have hblock : Projectivization.IsBlockingSet (r + 1) B := by
    intro S hS
    obtain ⟨v, hvD, hvS⟩ := hD S.submodule hS
    have hv0 : v ≠ 0 := fun h ↦ hD0 (h ▸ hvD)
    refine ⟨Projectivization.mk (ZMod 2) v hv0, ?_, v, hv0, hvD, rfl⟩
    exact (Projectivization.Subspace.mem_submodule_iff S hv0).mp hvS
  have hbb := bose_burton_zmod2 hr hblock
  have hcard : B.ncard ≤ D.ncard := by
    let g : {v : V // v ∈ D} → B := fun ⟨v, hv⟩ ↦
      let hv0 : v ≠ 0 := fun h ↦ hD0 (h ▸ hv)
      ⟨Projectivization.mk (ZMod 2) v hv0, v, hv0, hv, rfl⟩
    have hsurj : Function.Surjective g := by
      rintro ⟨p, v, hv0, hvD, rfl⟩
      exact ⟨⟨v, hvD⟩, rfl⟩
    rw [← Nat.card_coe_set_eq B, ← Nat.card_coe_set_eq D]
    exact Nat.card_le_card_of_surjective g hsurj
  exact hbb.trans hcard

/-- Two-adic Fourier support lower bound: for any nonempty subset $S \subseteq H$ of an
$m$-dimensional $\mathbb{F}_2$-vector space $H$, setting $r = \nu_2(|S|)$,
$|\mathrm{supp}(\widehat{\mathbf{1}_S})| \ge 2^{m - r}$. -/
theorem two_adic_fourierSupp_card {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [FiniteDimensional (ZMod 2) H] {S : Set H} (hS : S.Nonempty) :
    2 ^ (Module.finrank (ZMod 2) H - padicValNat 2 S.ncard) ≤
      (fourierSupp (S.indicator (fun _ ↦ (1 : ℝ)))).ncard := by
  classical
  have : Finite H := finite_ambient
  have : Finite (Module.Dual (ZMod 2) H) := finite_dual
  let f : H → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  let m : ℕ := Module.finrank (ZMod 2) H
  let r : ℕ := padicValNat 2 S.ncard
  have hS_pos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr hS
  have hS_le_H : S.ncard ≤ 2 ^ m := by
    have hle : S.ncard ≤ Nat.card H := by
      rw [← Nat.card_coe_set_eq S]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hHcard : Nat.card H = 2 ^ m := by
      have h := AffineSubspace.natCard_eq_pow_finrank_direction
        (s := (⊤ : AffineSubspace (ZMod 2) H)) ⟨0, AffineSubspace.mem_top _ _ _⟩
      rw [AffineSubspace.direction_top, finrank_top, Nat.card_zmod] at h
      simpa [m] using h
    exact hHcard ▸ hle
  have hr_dvd : 2 ^ r ∣ S.ncard := by
    rw [show r = multiplicity 2 S.ncard from Nat.padicValNat_def]
    exact pow_multiplicity_dvd 2 S.ncard
  have hr_le : r ≤ m := by
    have h2r_le : 2 ^ r ≤ 2 ^ m := (Nat.le_of_dvd hS_pos hr_dvd).trans hS_le_H
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2r_le
  by_cases hrm : r = m
  · have hrm' : padicValNat 2 S.ncard = m := hrm
    rw [hrm', Nat.sub_self, pow_zero]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, zero_mem_fourierSupp_indicator hS⟩
  · have hlt : r < m := lt_of_le_of_ne hr_le hrm
    have hdual_dim : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) H) = m :=
      Subspace.dual_finrank_eq
    let D : Set (Module.Dual (ZMod 2) H) := fourierSupp f \ {0}
    have hD0 : (0 : Module.Dual (ZMod 2) H) ∉ D := fun h ↦ h.2 rfl
    have hD_block : ∀ L : Submodule (ZMod 2) (Module.Dual (ZMod 2) H),
        Module.finrank (ZMod 2) L = r + 1 → (D ∩ L).Nonempty := by
      intro L hLdim
      by_contra hDisj
      rw [Set.not_nonempty_iff_eq_empty] at hDisj
      have hvanish : ∀ ξ ∈ L, ξ ≠ 0 → fourierTransform f ξ = 0 := by
        intro ξ hξL hξ0
        by_contra hne
        have hmem : ξ ∈ D ∩ L := ⟨⟨hne, hξ0⟩, hξL⟩
        rw [hDisj] at hmem
        exact hmem
      let U : Submodule (ZMod 2) H := L.dualCoannihilator
      have hU_ann : U.dualAnnihilator = L := Subspace.dualCoannihilator_dualAnnihilator_eq
      have hU_codim : m - Module.finrank (ZMod 2) U = r + 1 := by
        have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq L
        rw [hLdim] at hsum
        dsimp only [m, U]
        omega
      have hcoset := sum_coset_eq_fourier U f 0
      rw [hU_ann, hU_codim] at hcoset
      have hrhs_sum :
          ∑ ξ ∈ (Set.Finite.subset (@Set.finite_univ (Module.Dual (ZMod 2) H)
              (Module.finite_of_finite (ZMod 2)))
              (Set.subset_univ (L : Set (Module.Dual (ZMod 2) H)))).toFinset,
              fourierTransform f ξ * signZMod2 (ξ 0) =
            (S.ncard : ℝ) := by
        have hsingle : ∀ ξ ∈ (Set.Finite.subset (@Set.finite_univ (Module.Dual (ZMod 2) H)
              (Module.finite_of_finite (ZMod 2)))
              (Set.subset_univ (L : Set (Module.Dual (ZMod 2) H)))).toFinset,
            fourierTransform f ξ * signZMod2 (ξ 0) =
              if ξ = 0 then (S.ncard : ℝ) else 0 := by
          intro ξ hξ
          by_cases hξ0 : ξ = 0
          · subst hξ0
            simp [f, fourierTransform_indicator_zero]
          · simp [hξ0, hvanish ξ ((Set.Finite.mem_toFinset _).mp hξ) hξ0]
        rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
        simp [L.zero_mem]
      have hlhs_sum :
          ∑ u ∈ (Set.Finite.subset (@Set.finite_univ H (Module.finite_of_finite (ZMod 2)))
              (Set.subset_univ (U : Set H))).toFinset,
              f (0 + u) =
            ((S ∩ (U : Set H)).ncard : ℝ) := by
        have hterm : ∀ u ∈ (Set.Finite.subset (@Set.finite_univ H
              (Module.finite_of_finite (ZMod 2)))
              (Set.subset_univ (U : Set H))).toFinset,
            f (0 + u) = if u ∈ S then (1 : ℝ) else 0 := by
          intro u _
          rw [zero_add]
          by_cases hu : u ∈ S
          · simp [f, hu]
          · simp [f, hu]
        rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
        congr 1
        rw [← Set.ncard_coe_finset]
        congr 1
        ext u
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, SetLike.mem_coe,
          Set.mem_inter_iff]
        exact and_comm
      rw [hlhs_sum, hrhs_sum] at hcoset
      have hdvd_real : ((2 ^ (r + 1) * (S ∩ (U : Set H)).ncard : ℕ) : ℝ) = (S.ncard : ℝ) := by
        push_cast
        have h2ne : ((2 : ℝ) ^ (r + 1)) ≠ 0 := by positivity
        rw [mul_comm, hcoset, mul_right_comm, inv_mul_cancel₀ h2ne, one_mul]
      have hdvd : 2 ^ (r + 1) ∣ S.ncard := by
        refine ⟨(S ∩ (U : Set H)).ncard, ?_⟩
        exact_mod_cast hdvd_real.symm
      have hnot_dvd : ¬ r + 1 ≤ r := Nat.not_succ_le_self r
      have hle_val : r + 1 ≤ multiplicity 2 S.ncard :=
        (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hS_pos.ne').mp hdvd
      rw [← Nat.padicValNat_def] at hle_val
      exact hnot_dvd hle_val
    have hbb := bose_burton_zmod2_vectors (V := Module.Dual (ZMod 2) H)
      (hdual_dim.symm ▸ hlt) hD0 hD_block
    rw [hdual_dim] at hbb
    have h0mem : (0 : Module.Dual (ZMod 2) H) ∈ fourierSupp f :=
      zero_mem_fourierSupp_indicator hS
    have hcard_union : (fourierSupp f).ncard = D.ncard + 1 := by
      have hpart : insert (0 : Module.Dual (ZMod 2) H) D = fourierSupp f :=
        Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem h0mem)
      rw [← hpart, Set.ncard_insert_of_notMem hD0 (Set.toFinite D)]
    have hpow_pos : 1 ≤ 2 ^ (m - r) := Nat.one_le_pow _ _ (by norm_num)
    calc 2 ^ (Module.finrank (ZMod 2) H - padicValNat 2 S.ncard)
        = (2 ^ (m - r) - 1) + 1 := (Nat.sub_add_cancel hpow_pos).symm
      _ ≤ D.ncard + 1 := Nat.add_le_add_right hbb 1
      _ = (fourierSupp (S.indicator (fun _ ↦ (1 : ℝ)))).ncard := hcard_union.symm

end BoseBurtonAndSupport

end Papers.arxiv_2607_25920
