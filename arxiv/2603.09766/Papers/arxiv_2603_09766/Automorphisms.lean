module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithat Konuralp Demir, "Foundations and
   Classification of Invariant Subalgebras of Grassmann Algebra", arXiv:2603.09766,
   https://arxiv.org/abs/2603.09766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09766.WedgeBasis
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.DerivationConnection.BimoduleDeriv
public import PaperLib.LinearAlgebra.ExteriorAlgebra.GradedFrobenius
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Automorphisms and Inner Derivations of the Exterior Algebra

Formalization of the structure of the algebra automorphism group `Aut_K(ExteriorAlgebra K V)`
and inner derivations of the exterior algebra:

* the augmentation map `ExteriorAlgebra.algebraMapInv`, the unique maximal ideal
  `exteriorMaximalIdeal = ⨁_{i ≥ 1} A_i`, and the local algebra structure on
  `ExteriorAlgebra K V` for finite-dimensional `V`;
* the multiplicative ideal filtration `exteriorIdealFiltration K V k = M^k`, stabilization of
  `M^k` under every algebra automorphism `σ`, and the induced linear automorphisms on
  filtration quotients `M^k / M^{k+1}`;
* the canonical projection `autToGL : Aut_K(ExteriorAlgebra K V) →* (V ≃ₗ[K] V)`, the splitting
  section `glToAut : (V ≃ₗ[K] V) →* Aut_K(ExteriorAlgebra K V)`, the split short exact sequence
  `1 → N → Γ → GL(V) → 1`, and the semidirect product decomposition `Γ ≃* N ⋊ GL(V)`;
* concrete grade-preserving cyclic basis automorphisms on `Fin n → K`;
* inner derivations `TauCeti.BimoduleDerivation.innerDerivation R a` (`D_a(x) = [a, x]`),
  nilpotency `D_a ∘ D_b = 0` for odd `a, b`, and exponential automorphisms `exp(D_a) = 1 + D_a`
  lying in the normal subgroup `N`.

## Main declarations

* `Papers.«arxiv-2603.09766».exteriorMaximalIdeal`: the maximal ideal of multivectors with zero
  scalar part (`RingHom.ker ExteriorAlgebra.algebraMapInv.toRingHom`).
* `Papers.«arxiv-2603.09766».exteriorAlgebra_isLocalRing`: `ExteriorAlgebra K V` is a local ring
  when `V` is finite-dimensional.
* `Papers.«arxiv-2603.09766».exteriorIdealFiltration`: the filtration `M^k` of ideals.
* `Papers.«arxiv-2603.09766».aut_stabilizes_idealFiltration`: every algebra automorphism maps
  `M^k` onto `M^k`.
* `Papers.«arxiv-2603.09766».inducedFiltrationQuotientEquiv`: induced linear automorphism on
  `M^k / M^{k+1}`.
* `Papers.«arxiv-2603.09766».glToAut`: multiplicative extension of `V ≃ₗ[K] V` to grade-preserving
  algebra automorphisms.
* `Papers.«arxiv-2603.09766».autToGL`: restriction of an algebra automorphism to `M^1 / M^2 ≃ V`.
* `Papers.«arxiv-2603.09766».higherOrderAutSubgroup`: the normal subgroup `N = ker(autToGL)`.
* `Papers.«arxiv-2603.09766».autEquivSemidirectProduct`: the semidirect product isomorphism
  `Aut_K(ExteriorAlgebra K V) ≃* N ⋊ GL(V)`.
* `Papers.«arxiv-2603.09766».innerDerivation_comp_innerDerivation_eq_zero`: `D_a (D_b x) = 0` for
  `a, b ∈ A_{odd}`.
* `Papers.«arxiv-2603.09766».expInnerDerivation`: the exponential automorphism `exp(D_a) = 1 + D_a`
  for `a ∈ A_{odd}`.

## Source correspondence

Formalizes Section 5.1 (`sec5_properties.tex`, lines 1–252) of `arXiv:2603.09766v1`.
-/

public section

namespace Papers.arxiv_2603_09766

open scoped DirectSum

section AugmentationAndLocalAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every homogeneous element of positive grade lies in the kernel of
`ExteriorAlgebra.algebraMapInv`. -/
theorem algebraMapInv_eq_zero_of_mem_exteriorGrade {k : ℕ} (hk : 1 ≤ k)
    {x : ExteriorAlgebra R M} (hx : x ∈ exteriorGrade R M k) :
    ExteriorAlgebra.algebraMapInv (R := R) (M := M) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hx
  exact ExteriorAlgebra.mem_augIdeal_iff.mp
    (ExteriorAlgebra.exteriorPower_succ_le_augIdeal m hx)

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- The maximal ideal `M = ker(ExteriorAlgebra.algebraMapInv)` of `ExteriorAlgebra K V` consisting
of multivectors with zero scalar component. -/
@[expose]
def exteriorMaximalIdeal : Ideal (ExteriorAlgebra K V) :=
  RingHom.ker (ExteriorAlgebra.algebraMapInv (R := K) (M := V)).toRingHom

@[simp]
theorem mem_exteriorMaximalIdeal_iff (x : ExteriorAlgebra K V) :
    x ∈ exteriorMaximalIdeal K V ↔ ExteriorAlgebra.algebraMapInv x = 0 :=
  Iff.rfl

/-- As a `K`-submodule, `exteriorMaximalIdeal K V` coincides with `ExteriorAlgebra.augIdeal K V`. -/
theorem exteriorMaximalIdeal_restrictScalars_eq_augIdeal :
    (exteriorMaximalIdeal K V).restrictScalars K = ExteriorAlgebra.augIdeal K V :=
  rfl

/-- Every positive homogeneous grade `A_k` (`k ≥ 1`) is contained in `exteriorMaximalIdeal`. -/
theorem exteriorGrade_le_exteriorMaximalIdeal {k : ℕ} (hk : 1 ≤ k) :
    exteriorGrade K V k ≤ (exteriorMaximalIdeal K V).restrictScalars K :=
  fun _ hx => algebraMapInv_eq_zero_of_mem_exteriorGrade hk hx

/-- As a `K`-vector space, `exteriorMaximalIdeal K V` equals `⨆ i ≥ 1, exteriorGrade K V i`. -/
theorem exteriorMaximalIdeal_restrictScalars_eq_iSup :
    (exteriorMaximalIdeal K V).restrictScalars K =
      ⨆ (i : ℕ) (_ : 1 ≤ i), exteriorGrade K V i := by
  rw [exteriorMaximalIdeal_restrictScalars_eq_augIdeal,
    ExteriorAlgebra.augIdeal_eq_iSup_exteriorPower]
  refine le_antisymm (iSup_le fun p => ?_) (iSup₂_le fun i hi => ?_)
  · exact le_iSup₂ (f := fun (j : ℕ) (_ : 1 ≤ j) => exteriorGrade K V j) (p + 1) (by omega)
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact Nat.add_comm 1 p ▸ le_iSup (fun q : ℕ => ⋀[K]^(q + 1) V) p

/-- An element of `ExteriorAlgebra K V` lies in `exteriorMaximalIdeal K V` if and only if its
grade-`0` direct-sum component vanishes. -/
theorem mem_exteriorMaximalIdeal_iff_decompose_zero (x : ExteriorAlgebra K V) :
    x ∈ exteriorMaximalIdeal K V ↔
      (DirectSum.decompose (exteriorGrade K V) x 0 : ExteriorAlgebra K V) = 0 := by
  classical
  refine ⟨fun hx => ?_, fun h0 => ?_⟩
  · have hmem : x ∈ ⨆ (i : ℕ) (_ : 1 ≤ i), exteriorGrade K V i := by
      rwa [← exteriorMaximalIdeal_restrictScalars_eq_iSup]
    clear hx
    induction hmem using Submodule.iSup_induction' with
    | mem i u hu =>
      induction hu using Submodule.iSup_induction' with
      | mem hi v hv =>
        have hne : i ≠ 0 := by omega
        have hdz :
            DirectSum.decompose (exteriorGrade K V) (⟨v, hv⟩ : exteriorGrade K V i) =
              DirectSum.of (fun m => exteriorGrade K V m) i ⟨v, hv⟩ :=
          DirectSum.decompose_coe (exteriorGrade K V) ⟨v, hv⟩
        change (DirectSum.decompose (exteriorGrade K V)
          ((⟨v, hv⟩ : exteriorGrade K V i) : ExteriorAlgebra K V) 0 : ExteriorAlgebra K V) = 0
        rw [hdz, DirectSum.of_eq_of_ne _ _ _ hne.symm, Submodule.coe_zero]
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        change ((DirectSum.decomposeAddEquiv (exteriorGrade K V)) (u₁ + u₂) 0 :
          ExteriorAlgebra K V) = 0
        rw [map_add, DirectSum.add_apply, Submodule.coe_add,
          DirectSum.decomposeAddEquiv_apply, DirectSum.decomposeAddEquiv_apply, ih₁, ih₂, add_zero]
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      change ((DirectSum.decomposeAddEquiv (exteriorGrade K V)) (u₁ + u₂) 0 :
        ExteriorAlgebra K V) = 0
      rw [map_add, DirectSum.add_apply, Submodule.coe_add,
        DirectSum.decomposeAddEquiv_apply, DirectSum.decomposeAddEquiv_apply, ih₁, ih₂, add_zero]
  · have hsum := DirectSum.sum_support_decompose (exteriorGrade K V) x
    rw [mem_exteriorMaximalIdeal_iff, ← hsum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = 0
    · subst hi; rw [h0, map_zero]
    · exact algebraMapInv_eq_zero_of_mem_exteriorGrade (Nat.one_le_iff_ne_zero.mpr hi)
        (DirectSum.decompose (exteriorGrade K V) x i).2

/-- `exteriorMaximalIdeal K V` is a maximal ideal of `ExteriorAlgebra K V`. -/
theorem exteriorMaximalIdeal_isMaximal :
    (exteriorMaximalIdeal K V).IsMaximal := by
  refine Ideal.isMaximal_def.mpr ⟨?_, fun J hlt => ?_⟩
  · intro htop
    have h1 : (1 : ExteriorAlgebra K V) ∈ exteriorMaximalIdeal K V := htop ▸ Submodule.mem_top
    simp at h1
  · obtain ⟨hle, x, hxJ, hxM⟩ := IsConcreteLE.lt_iff_le_and_exists.mp hlt
    have hc : ExteriorAlgebra.algebraMapInv (R := K) (M := V) x ≠ 0 := hxM
    have hsub : x - algebraMap K (ExteriorAlgebra K V)
        (ExteriorAlgebra.algebraMapInv (R := K) (M := V) x) ∈ J :=
      hle (by simp)
    have halg : algebraMap K (ExteriorAlgebra K V)
        (ExteriorAlgebra.algebraMapInv (R := K) (M := V) x) ∈ J := by
      simpa using J.sub_mem hxJ hsub
    have hone : (1 : ExteriorAlgebra K V) ∈ J := by
      have hmul := J.mul_mem_left (algebraMap K (ExteriorAlgebra K V)
        (ExteriorAlgebra.algebraMapInv (R := K) (M := V) x)⁻¹) halg
      rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at hmul
    exact (Ideal.eq_top_iff_one J).mpr hone

/-- The multiplicative filtration of ideals `M^k = (exteriorMaximalIdeal K V) ^ k`. -/
@[expose]
def exteriorIdealFiltration (k : ℕ) : Ideal (ExteriorAlgebra K V) :=
  (exteriorMaximalIdeal K V) ^ k

@[simp]
theorem exteriorIdealFiltration_zero :
    exteriorIdealFiltration K V 0 = ⊤ := by
  rw [exteriorIdealFiltration, Submodule.pow_zero, Ideal.one_eq_top]

@[simp]
theorem exteriorIdealFiltration_one :
    exteriorIdealFiltration K V 1 = exteriorMaximalIdeal K V :=
  Submodule.pow_one _

theorem exteriorIdealFiltration_antitone :
    Antitone (exteriorIdealFiltration K V) :=
  fun _ _ h => Ideal.pow_le_pow_right h

private lemma idealFiltration_mul_mem_right (i : ℕ) {a : ExteriorAlgebra K V}
    (ha : a ∈ exteriorIdealFiltration K V i) (b : ExteriorAlgebra K V) :
    a * b ∈ exteriorIdealFiltration K V i := by
  induction i generalizing a b with
  | zero =>
    rw [exteriorIdealFiltration_zero]; exact Submodule.mem_top
  | succ i _ =>
    change a ∈ (exteriorMaximalIdeal K V) ^ (i + 1) at ha
    rw [Submodule.pow_succ (exteriorMaximalIdeal K V)] at ha
    refine Submodule.mul_induction_on ha ?_
      (fun _ _ ih1 ih2 => by rw [add_mul]; exact Submodule.add_mem _ ih1 ih2)
    intro u hu v hv
    rw [mul_assoc]
    have hvb : v * b ∈ exteriorMaximalIdeal K V := by
      rw [mem_exteriorMaximalIdeal_iff, map_mul, (mem_exteriorMaximalIdeal_iff K V v).mp hv,
        zero_mul]
    exact Ideal.mul_mem_mul hu hvb

theorem exteriorIdealFiltration_mul_le (i j : ℕ) :
    exteriorIdealFiltration K V i * exteriorIdealFiltration K V j ≤
      exteriorIdealFiltration K V (i + j) := by
  by_cases hj : j = 0
  · subst hj
    rw [add_zero, exteriorIdealFiltration_zero]
    intro x hx
    exact Submodule.mul_induction_on hx (fun a ha b _ => idealFiltration_mul_mem_right K V i ha b)
      (fun _ _ => Submodule.add_mem _)
  · change (exteriorMaximalIdeal K V) ^ i * (exteriorMaximalIdeal K V) ^ j ≤
      (exteriorMaximalIdeal K V) ^ (i + j)
    rw [← Submodule.pow_add]
    exact hj

private lemma pow_range_iota_le_filtration (n : ℕ) :
    (LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V)) ^ n ≤
      (exteriorIdealFiltration K V n).restrictScalars K := by
  induction n with
  | zero =>
    rw [Submodule.pow_zero, exteriorIdealFiltration_zero, Submodule.restrictScalars_top]
    exact le_top
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn
      simp only [zero_add, Submodule.pow_one, exteriorIdealFiltration_one]
      rintro _ ⟨w, rfl⟩
      simp
    · rw [Submodule.pow_succ' _ hn]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ (fun _ _ => Submodule.add_mem _)
      intro u hu v hv
      obtain ⟨w, rfl⟩ := hu
      have hw : ExteriorAlgebra.ι K w ∈ exteriorMaximalIdeal K V := by simp
      change ExteriorAlgebra.ι K w * v ∈ (exteriorMaximalIdeal K V) ^ (n + 1)
      rw [Submodule.pow_succ' _ hn]
      exact Ideal.mul_mem_mul hw (ih hv)

/-- Every homogeneous grade `A_i` with `k ≤ i` lies in `exteriorIdealFiltration K V k`. -/
theorem exteriorGrade_le_exteriorIdealFiltration {k i : ℕ} (hki : k ≤ i) :
    exteriorGrade K V i ≤ (exteriorIdealFiltration K V k).restrictScalars K :=
  le_trans (pow_range_iota_le_filtration K V i)
    (Submodule.restrictScalars_mono K (exteriorIdealFiltration_antitone K V hki))

/-- As a `K`-vector space, `exteriorIdealFiltration K V k` equals
`⨆ i ≥ k, exteriorGrade K V i`. -/
theorem exteriorIdealFiltration_restrictScalars_eq_iSup (k : ℕ) :
    (exteriorIdealFiltration K V k).restrictScalars K =
      ⨆ (i : ℕ) (_ : k ≤ i), exteriorGrade K V i := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => exteriorGrade_le_exteriorIdealFiltration K V hi)
  induction k with
  | zero =>
    rw [exteriorIdealFiltration_zero, Submodule.restrictScalars_top, top_le_iff,
      Submodule.eq_top_iff']
    intro x
    induction x using DirectSum.Decomposition.inductionOn (exteriorGrade K V) with
    | zero => exact Submodule.zero_mem _
    | add _ _ hx hy => exact Submodule.add_mem _ hx hy
    | @homogeneous i y =>
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (Nat.zero_le i) y.2)
  | succ k ih =>
    have hpow : exteriorIdealFiltration K V (k + 1) =
        exteriorIdealFiltration K V k * exteriorMaximalIdeal K V :=
      Submodule.pow_succ (exteriorMaximalIdeal K V)
    have hmul_el : ∀ a ∈ ⨆ (i : ℕ) (_ : k ≤ i), exteriorGrade K V i,
        ∀ b ∈ ⨆ (j : ℕ) (_ : 1 ≤ j), exteriorGrade K V j,
          a * b ∈ ⨆ (i : ℕ) (_ : k + 1 ≤ i), exteriorGrade K V i := by
      intro a ha b hb
      induction ha using Submodule.iSup_induction' with
      | mem i u hu =>
        induction hu using Submodule.iSup_induction' with
        | mem hki u hu =>
          induction hb using Submodule.iSup_induction' with
          | mem j v hv =>
            induction hv using Submodule.iSup_induction' with
            | mem h1j v hv =>
              refine Submodule.mem_iSup_of_mem (i + j)
                (Submodule.mem_iSup_of_mem (by omega) ?_)
              exact exteriorGrade_mul_mem K V hu hv
            | zero => simp
            | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
          | zero => simp
          | add v₁ v₂ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
        | zero => simp
        | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
    have hmul : ∀ z ∈ exteriorIdealFiltration K V k * exteriorMaximalIdeal K V,
        z ∈ ⨆ (i : ℕ) (_ : k + 1 ≤ i), exteriorGrade K V i := by
      intro z hz
      refine Submodule.mul_induction_on hz ?_ (fun _ _ => Submodule.add_mem _)
      intro a ha b hb
      exact hmul_el a (ih ha) b (exteriorMaximalIdeal_restrictScalars_eq_iSup K V ▸ hb)
    intro x hx
    exact hmul x (hpow ▸ hx)

/-- In finite dimension, `exteriorIdealFiltration K V k = ⊥` whenever `Module.finrank K V < k`. -/
theorem exteriorIdealFiltration_eq_bot_of_finrank_lt [FiniteDimensional K V] {k : ℕ}
    (hk : Module.finrank K V < k) :
    exteriorIdealFiltration K V k = ⊥ := by
  rw [← Submodule.restrictScalars_inj K, exteriorIdealFiltration_restrictScalars_eq_iSup,
    Submodule.restrictScalars_bot]
  refine iSup₂_eq_bot.mpr fun i hi => ?_
  exact exteriorGrade_eq_zero_of_finrank_lt (lt_of_lt_of_le hk hi)

/-- Every element of `exteriorMaximalIdeal K V` is nilpotent of index at most
`Module.finrank K V + 1`. -/
theorem pow_succ_finrank_eq_zero_of_mem_maximalIdeal [FiniteDimensional K V]
    {m : ExteriorAlgebra K V} (hm : m ∈ exteriorMaximalIdeal K V) :
    m ^ (Module.finrank K V + 1) = 0 := by
  have hmem : m ^ (Module.finrank K V + 1) ∈
      exteriorIdealFiltration K V (Module.finrank K V + 1) :=
    Ideal.pow_mem_pow hm (Module.finrank K V + 1)
  rw [exteriorIdealFiltration_eq_bot_of_finrank_lt K V (Nat.lt_succ_self _)] at hmem
  simpa using hmem

private lemma one_sub_mul_geom_sum {A : Type*} [Ring A] (u : A) (n : ℕ) :
    (1 - u) * (∑ k ∈ Finset.range (n + 1), u ^ k) = 1 - u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

private lemma geom_sum_mul_one_sub {A : Type*} [Ring A] (u : A) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), u ^ k) * (1 - u) = 1 - u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
    abel

/-- Every element outside `exteriorMaximalIdeal K V` is a unit, with explicit geometric-series
inverse. -/
theorem isUnit_of_notMem_exteriorMaximalIdeal [FiniteDimensional K V]
    {x : ExteriorAlgebra K V} (hx : x ∉ exteriorMaximalIdeal K V) :
    IsUnit x := by
  set c : K := ExteriorAlgebra.algebraMapInv (R := K) (M := V) x
  have hc : c ≠ 0 := hx
  set m : ExteriorAlgebra K V := x - algebraMap K (ExteriorAlgebra K V) c
  have hm : m ∈ exteriorMaximalIdeal K V := by
    simp [m, c]
  set n : ℕ := Module.finrank K V
  set u : ExteriorAlgebra K V := -c⁻¹ • m
  have hu_nilp : u ^ (n + 1) = 0 := by
    dsimp only [u]
    rw [neg_smul, neg_pow, smul_pow, pow_succ_finrank_eq_zero_of_mem_maximalIdeal K V hm,
      smul_zero, mul_zero]
  have hx_eq : x = algebraMap K (ExteriorAlgebra K V) c * (1 - u) := by
    have h1 : algebraMap K (ExteriorAlgebra K V) c * u = -m := by
      dsimp only [u]
      rw [neg_smul, mul_neg, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc,
        map_one, one_mul]
    rw [mul_sub, mul_one, h1, sub_neg_eq_add]
    simp [m]
  set inv_x : ExteriorAlgebra K V :=
    (∑ k ∈ Finset.range (n + 1), u ^ k) * algebraMap K (ExteriorAlgebra K V) c⁻¹
  have hgeom_left : (1 - u) * (∑ k ∈ Finset.range (n + 1), u ^ k) = 1 := by
    rw [one_sub_mul_geom_sum, hu_nilp, sub_zero]
  have hgeom_right : (∑ k ∈ Finset.range (n + 1), u ^ k) * (1 - u) = 1 := by
    rw [geom_sum_mul_one_sub, hu_nilp, sub_zero]
  refine ⟨⟨x, inv_x, ?_, ?_⟩, rfl⟩
  · calc
      x * inv_x
        = algebraMap K (ExteriorAlgebra K V) c *
            (((1 - u) * (∑ k ∈ Finset.range (n + 1), u ^ k)) *
              algebraMap K (ExteriorAlgebra K V) c⁻¹) := by
          dsimp only [inv_x]; rw [hx_eq]; simp only [mul_assoc]
      _ = algebraMap K (ExteriorAlgebra K V) c * algebraMap K (ExteriorAlgebra K V) c⁻¹ := by
          rw [hgeom_left, one_mul]
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  · calc
      inv_x * x
        = (∑ k ∈ Finset.range (n + 1), u ^ k) *
            ((algebraMap K (ExteriorAlgebra K V) c⁻¹ * algebraMap K (ExteriorAlgebra K V) c) *
              (1 - u)) := by
          dsimp only [inv_x]; rw [hx_eq]; simp only [mul_assoc]
      _ = (∑ k ∈ Finset.range (n + 1), u ^ k) * (1 - u) := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      _ = 1 := hgeom_right

/-- An element of `ExteriorAlgebra K V` (`V` finite-dimensional) is a unit if and only if it lies
outside `exteriorMaximalIdeal K V`. -/
theorem isUnit_iff_notMem_exteriorMaximalIdeal [FiniteDimensional K V]
    (x : ExteriorAlgebra K V) :
    IsUnit x ↔ x ∉ exteriorMaximalIdeal K V := by
  refine ⟨fun hunit hmem => ?_, isUnit_of_notMem_exteriorMaximalIdeal K V⟩
  have hunit' : IsUnit (ExteriorAlgebra.algebraMapInv (R := K) (M := V) x) :=
    hunit.map (ExteriorAlgebra.algebraMapInv (R := K) (M := V)).toRingHom
  rw [(mem_exteriorMaximalIdeal_iff K V x).mp hmem] at hunit'
  exact not_isUnit_zero hunit'

/-- For finite-dimensional `V`, `ExteriorAlgebra K V` is a local ring. -/
theorem exteriorAlgebra_isLocalRing [FiniteDimensional K V] :
    IsLocalRing (ExteriorAlgebra K V) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    by_cases ha : a ∈ exteriorMaximalIdeal K V
    · right
      refine isUnit_of_notMem_exteriorMaximalIdeal K V ?_
      rw [mem_exteriorMaximalIdeal_iff, map_sub, map_one,
        (mem_exteriorMaximalIdeal_iff K V a).mp ha, sub_zero]
      exact one_ne_zero
    · exact Or.inl (isUnit_of_notMem_exteriorMaximalIdeal K V ha)

/-- `exteriorMaximalIdeal K V` is the unique maximal ideal of `ExteriorAlgebra K V` when `V` is
finite-dimensional. -/
theorem exteriorMaximalIdeal_unique [FiniteDimensional K V]
    (J : Ideal (ExteriorAlgebra K V)) (hJ : J.IsMaximal) :
    J = exteriorMaximalIdeal K V := by
  have hle : J ≤ exteriorMaximalIdeal K V := by
    intro x hx
    by_contra hx_not
    have hunit : IsUnit x := isUnit_of_notMem_exteriorMaximalIdeal K V hx_not
    exact hJ.ne_top (J.eq_top_of_isUnit_mem hx hunit)
  exact hJ.eq_of_le (exteriorMaximalIdeal_isMaximal K V).ne_top hle

end AugmentationAndLocalAlgebra

section AutomorphismFiltrationAction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma algebraMapInv_comp_algHom (f : ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K V) :
    (ExteriorAlgebra.algebraMapInv (R := K) (M := V)).comp f =
      ExteriorAlgebra.algebraMapInv := by
  apply ExteriorAlgebra.hom_ext
  ext v
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.comp_apply, ExteriorAlgebra.algebraMapInv_ι]
  have hsq :
      (ExteriorAlgebra.algebraMapInv (R := K) (M := V) (f (ExteriorAlgebra.ι K v))) ^ 2 = 0 := by
    rw [← map_pow (ExteriorAlgebra.algebraMapInv (R := K) (M := V)), ← map_pow f, sq,
      ExteriorAlgebra.ι_sq_zero, map_zero, map_zero]
  exact sq_eq_zero_iff.mp hsq

/-- Every `K`-algebra automorphism `σ` stabilizes `exteriorMaximalIdeal K V`. -/
theorem aut_stabilizes_maximalIdeal (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) :
    Ideal.map σ.toRingHom (exteriorMaximalIdeal K V) = exteriorMaximalIdeal K V := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective σ.toRingHom σ.surjective]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_exteriorMaximalIdeal_iff] at hx ⊢
    have hcomp := AlgHom.congr_fun (algebraMapInv_comp_algHom σ.toAlgHom) x
    simpa [hx] using hcomp
  · intro hy
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    rw [mem_exteriorMaximalIdeal_iff] at hy ⊢
    have hcomp := AlgHom.congr_fun (algebraMapInv_comp_algHom σ.symm.toAlgHom) y
    simpa [hy] using hcomp

private lemma ideal_map_pow_of_surjective {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R) (k : ℕ) :
    Ideal.map f (I ^ k) = (Ideal.map f I) ^ k := by
  have hmul : ∀ A B : Ideal R, Ideal.map f (A * B) = Ideal.map f A * Ideal.map f B := by
    intro A B
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Submodule.mul_le]
      intro a ha b hb
      rw [Ideal.mem_comap, map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem f ha) (Ideal.mem_map_of_mem f hb)
    · rw [Submodule.mul_le]
      intro x hx y hy
      rw [Ideal.mem_map_iff_of_surjective f hf] at hx hy ⊢
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a * b, Ideal.mul_mem_mul ha hb, map_mul f a b⟩
  induction k with
  | zero =>
    rw [Submodule.pow_zero, Submodule.pow_zero, Ideal.one_eq_top, Ideal.one_eq_top, Ideal.map_top]
  | succ k ih =>
    rw [Submodule.pow_succ, Submodule.pow_succ, hmul, ih]

/-- Every `K`-algebra automorphism `σ` stabilizes `exteriorIdealFiltration K V k` for all `k`. -/
theorem aut_stabilizes_idealFiltration (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V)
    (k : ℕ) :
    Ideal.map σ.toRingHom (exteriorIdealFiltration K V k) = exteriorIdealFiltration K V k := by
  change Ideal.map σ.toRingHom ((exteriorMaximalIdeal K V) ^ k) = (exteriorMaximalIdeal K V) ^ k
  rw [ideal_map_pow_of_surjective σ.toRingHom σ.surjective, aut_stabilizes_maximalIdeal]

theorem aut_mem_idealFiltration_iff (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V)
    (k : ℕ) (x : ExteriorAlgebra K V) :
    σ x ∈ exteriorIdealFiltration K V k ↔ x ∈ exteriorIdealFiltration K V k := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · have hmap := aut_stabilizes_idealFiltration σ.symm k
    have hmem : σ.symm (σ x) ∈ Ideal.map σ.symm.toRingHom (exteriorIdealFiltration K V k) :=
      Ideal.mem_map_of_mem σ.symm.toRingHom hx
    rw [hmap, AlgEquiv.symm_apply_apply] at hmem
    exact hmem
  · have hmap := aut_stabilizes_idealFiltration σ k
    have hmem : σ x ∈ Ideal.map σ.toRingHom (exteriorIdealFiltration K V k) :=
      Ideal.mem_map_of_mem σ.toRingHom hx
    rw [hmap] at hmem
    exact hmem

variable (K V) in
/-- The `K`-submodule `M^{k+1}` viewed inside `M^k`. -/
@[expose]
def subFiltration (k : ℕ) :
    Submodule K (exteriorIdealFiltration K V k) :=
  Submodule.comap ((exteriorIdealFiltration K V k).restrictScalars K).subtype
    ((exteriorIdealFiltration K V (k + 1)).restrictScalars K)

/-- The `K`-linear automorphism of `M^k` induced by `σ`. -/
@[expose]
def filtrationLevelLinearEquiv
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) (k : ℕ) :
    exteriorIdealFiltration K V k ≃ₗ[K] exteriorIdealFiltration K V k where
  toFun x := ⟨σ x.1, (aut_mem_idealFiltration_iff σ k x.1).mpr x.2⟩
  invFun x := ⟨σ.symm x.1, (aut_mem_idealFiltration_iff σ.symm k x.1).mpr x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul σ c x.1)

/-- The `K`-linear automorphism of `M^k / M^{k+1}` induced by `σ : ExteriorAlgebra K V ≃ₐ[K] _`. -/
@[expose]
def inducedFiltrationQuotientEquiv
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) (k : ℕ) :
    (exteriorIdealFiltration K V k ⧸ subFiltration K V k) ≃ₗ[K]
      (exteriorIdealFiltration K V k ⧸ subFiltration K V k) :=
  Submodule.Quotient.equiv (subFiltration K V k) (subFiltration K V k)
    (filtrationLevelLinearEquiv σ k)
    (by
      ext x
      simp only [Submodule.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, hyx⟩
        have h1 : σ y.1 = x.1 := congrArg Subtype.val hyx
        change x.1 ∈ exteriorIdealFiltration K V (k + 1)
        rw [← h1]
        exact (aut_mem_idealFiltration_iff σ (k + 1) y.1).mpr hy
      · intro hx
        refine ⟨⟨σ.symm x.1, (aut_mem_idealFiltration_iff σ.symm k x.1).mpr x.2⟩,
          (aut_mem_idealFiltration_iff σ.symm (k + 1) x.1).mpr hx, ?_⟩
        exact Subtype.ext (σ.apply_symm_apply x.1))

@[simp]
theorem inducedFiltrationQuotientEquiv_mk
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) (k : ℕ)
    (x : exteriorIdealFiltration K V k) :
    inducedFiltrationQuotientEquiv σ k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨σ x.1, (aut_mem_idealFiltration_iff σ k x.1).mpr x.2⟩ :=
  rfl

theorem inducedFiltrationQuotientEquiv_one (k : ℕ) :
    inducedFiltrationQuotientEquiv (1 : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) k =
      LinearEquiv.refl K _ := by
  refine LinearEquiv.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H x => rfl

theorem inducedFiltrationQuotientEquiv_mul
    (σ τ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) (k : ℕ) :
    inducedFiltrationQuotientEquiv (σ * τ) k =
      (inducedFiltrationQuotientEquiv τ k).trans (inducedFiltrationQuotientEquiv σ k) := by
  refine LinearEquiv.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H x => rfl

/-- On degree `0` (`M^0 / M^1`), every algebra automorphism induces the identity map. -/
theorem inducedFiltrationQuotientEquiv_zero_eq_id
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) :
    inducedFiltrationQuotientEquiv σ 0 = LinearEquiv.refl K _ := by
  refine LinearEquiv.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    simp only [inducedFiltrationQuotientEquiv_mk, LinearEquiv.refl_apply, Submodule.Quotient.eq]
    have hsub : ((⟨σ x.1, (aut_mem_idealFiltration_iff σ 0 x.1).mpr x.2⟩ - x :
        exteriorIdealFiltration K V 0) : ExteriorAlgebra K V) ∈
        exteriorIdealFiltration K V 1 := by
      rw [Submodule.coe_sub, exteriorIdealFiltration_one, mem_exteriorMaximalIdeal_iff, map_sub]
      have hcomp := AlgHom.congr_fun (algebraMapInv_comp_algHom σ.toAlgHom) x.1
      change ExteriorAlgebra.algebraMapInv (R := K) (M := V)
        ((σ : ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K V) x.1) -
        ExteriorAlgebra.algebraMapInv (R := K) (M := V) x.1 = 0
      rw [← AlgHom.comp_apply, hcomp, sub_self]
    exact hsub

/-- Canonical `K`-linear embedding `A_k →ₗ[K] M^k / M^{k+1}` identifying grade `k` with the
`k`-th filtration quotient. -/
def gradeToFiltrationQuotient (k : ℕ) :
    exteriorGrade K V k →ₗ[K] (exteriorIdealFiltration K V k ⧸ subFiltration K V k) where
  toFun x := Submodule.Quotient.mk ⟨x.1, exteriorGrade_le_exteriorIdealFiltration K V le_rfl x.2⟩
  map_add' x y := by rw [← Submodule.Quotient.mk_add]; rfl
  map_smul' c x := by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; rfl

/-- The canonical map `A_k →ₗ[K] M^k / M^{k+1}` is bijective (`A_k ≃ₗ[K] M^k / M^{k+1}`). -/
noncomputable def gradeEquivFiltrationQuotient (k : ℕ) :
    exteriorGrade K V k ≃ₗ[K] (exteriorIdealFiltration K V k ⧸ subFiltration K V k) :=
  LinearEquiv.ofBijective (gradeToFiltrationQuotient k)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, gradeToFiltrationQuotient, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.Quotient.mk_eq_zero] at hx
      have hdecomp_x :
          DirectSum.decompose (exteriorGrade K V) (x : ExteriorAlgebra K V) k = x := by
        rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
      have hgt : ∀ y ∈ ⨆ (i : ℕ) (_ : k + 1 ≤ i), exteriorGrade K V i,
          (DirectSum.decompose (exteriorGrade K V) y k : ExteriorAlgebra K V) = 0 := by
        intro y hy
        induction hy using Submodule.iSup_induction' with
        | mem i u hu =>
          induction hu using Submodule.iSup_induction' with
          | mem hki v hv =>
            have hne : k ≠ i := by omega
            have hdz :
                DirectSum.decompose (exteriorGrade K V) (⟨v, hv⟩ : exteriorGrade K V i) =
                  DirectSum.of (fun m => exteriorGrade K V m) i ⟨v, hv⟩ :=
              DirectSum.decompose_coe (exteriorGrade K V) ⟨v, hv⟩
            change (DirectSum.decompose (exteriorGrade K V)
              ((⟨v, hv⟩ : exteriorGrade K V i) : ExteriorAlgebra K V) k :
              ExteriorAlgebra K V) = 0
            rw [hdz, DirectSum.of_eq_of_ne _ _ _ hne, Submodule.coe_zero]
          | zero => simp
          | add u₁ u₂ _ _ ih₁ ih₂ =>
            change ((DirectSum.decomposeAddEquiv (exteriorGrade K V)) (u₁ + u₂) k :
              ExteriorAlgebra K V) = 0
            rw [map_add, DirectSum.add_apply, Submodule.coe_add,
              DirectSum.decomposeAddEquiv_apply, DirectSum.decomposeAddEquiv_apply,
              ih₁, ih₂, add_zero]
        | zero => simp
        | add u₁ u₂ _ _ ih₁ ih₂ =>
          change ((DirectSum.decomposeAddEquiv (exteriorGrade K V)) (u₁ + u₂) k :
            ExteriorAlgebra K V) = 0
          rw [map_add, DirectSum.add_apply, Submodule.coe_add,
            DirectSum.decomposeAddEquiv_apply, DirectSum.decomposeAddEquiv_apply,
            ih₁, ih₂, add_zero]
      have hx' : (x : ExteriorAlgebra K V) ∈
          ⨆ (i : ℕ) (_ : k + 1 ≤ i), exteriorGrade K V i := by
        have hmem : (x : ExteriorAlgebra K V) ∈
            (exteriorIdealFiltration K V (k + 1)).restrictScalars K := hx
        rwa [exteriorIdealFiltration_restrictScalars_eq_iSup] at hmem
      have hdecomp_0 := hgt (x : ExteriorAlgebra K V) hx'
      ext
      exact (congrArg Subtype.val hdecomp_x).symm.trans hdecomp_0,
    by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H x =>
        obtain ⟨x, hx⟩ := x
        have hx' : x ∈ ⨆ (i : ℕ) (_ : k ≤ i), exteriorGrade K V i := by
          have hmem : x ∈ (exteriorIdealFiltration K V k).restrictScalars K := hx
          rwa [exteriorIdealFiltration_restrictScalars_eq_iSup] at hmem
        have hstep : ∀ (u₁ u₂ : ExteriorAlgebra K V)
            (hu₁' : u₁ ∈ exteriorIdealFiltration K V k)
            (hu₂' : u₂ ∈ exteriorIdealFiltration K V k),
            (∃ a₁, gradeToFiltrationQuotient k a₁ = Submodule.Quotient.mk ⟨u₁, hu₁'⟩) →
            (∃ a₂, gradeToFiltrationQuotient k a₂ = Submodule.Quotient.mk ⟨u₂, hu₂'⟩) →
            ∀ (hx : u₁ + u₂ ∈ exteriorIdealFiltration K V k),
            ∃ a, gradeToFiltrationQuotient k a = Submodule.Quotient.mk ⟨u₁ + u₂, hx⟩ := by
          intro u₁ u₂ hu₁' hu₂' ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ _
          exact ⟨a₁ + a₂, by rw [map_add, ha₁, ha₂, ← Submodule.Quotient.mk_add]; rfl⟩
        induction hx' using Submodule.iSup_induction' with
        | mem i u hu =>
          induction hu using Submodule.iSup_induction' with
          | mem hki v hv =>
            by_cases hik : i = k
            · subst hik
              exact ⟨⟨v, hv⟩, rfl⟩
            · refine ⟨0, ?_⟩
              rw [map_zero, Eq.comm, Submodule.Quotient.mk_eq_zero]
              change v ∈ exteriorIdealFiltration K V (k + 1)
              exact exteriorGrade_le_exteriorIdealFiltration K V (k := k + 1) (by omega) hv
          | zero => exact ⟨0, map_zero _⟩
          | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
            have hmem_filt : ∀ u, u ∈ ⨆ (_ : k ≤ i), exteriorGrade K V i →
                u ∈ exteriorIdealFiltration K V k := fun u hu => by
              change u ∈ (exteriorIdealFiltration K V k).restrictScalars K
              rw [exteriorIdealFiltration_restrictScalars_eq_iSup]
              exact Submodule.mem_iSup_of_mem i hu
            exact hstep u₁ u₂ (hmem_filt u₁ hu₁) (hmem_filt u₂ hu₂)
              (ih₁ (hmem_filt u₁ hu₁)) (ih₂ (hmem_filt u₂ hu₂)) hx
        | zero => exact ⟨0, map_zero _⟩
        | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
          have hmem_filt : ∀ u, u ∈ ⨆ (j : ℕ) (_ : k ≤ j), exteriorGrade K V j →
              u ∈ exteriorIdealFiltration K V k := fun u hu => by
            change u ∈ (exteriorIdealFiltration K V k).restrictScalars K
            rwa [exteriorIdealFiltration_restrictScalars_eq_iSup]
          exact hstep u₁ u₂ (hmem_filt u₁ hu₁) (hmem_filt u₂ hu₂)
            (ih₁ (hmem_filt u₁ hu₁)) (ih₂ (hmem_filt u₂ hu₂)) hx⟩

end AutomorphismFiltrationAction

section ShortExactSequenceAndSemidirectProduct

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- Canonical linear projection `ExteriorAlgebra K V →ₗ[K] V` extracting the grade-`1`
component. -/
@[expose]
def gradeOneProj : ExteriorAlgebra K V →ₗ[K] V :=
  ExteriorAlgebra.ιInv

@[simp]
theorem gradeOneProj_ι (v : V) :
    gradeOneProj K V (ExteriorAlgebra.ι K v) = v :=
  ExteriorAlgebra.ι_leftInverse v

@[simp]
theorem gradeOneProj_algebraMap (c : K) :
    gradeOneProj K V (algebraMap K (ExteriorAlgebra K V) c) = 0 := by
  let _ : Module Kᵐᵒᵖ V := Module.compHom _ ((RingHom.id K).fromOpposite mul_comm)
  have _ : IsCentralScalar K V := ⟨fun _ _ => rfl⟩
  change (TrivSqZeroExt.sndHom K V) (ExteriorAlgebra.toTrivSqZeroExt (algebraMap K _ c)) = 0
  rw [AlgHom.commutes]
  rfl

variable {K V}

/-- `gradeOneProj` vanishes on all elements of `exteriorIdealFiltration K V 2`. -/
theorem gradeOneProj_eq_zero_of_mem_filtration_two {x : ExteriorAlgebra K V}
    (hx : x ∈ exteriorIdealFiltration K V 2) :
    gradeOneProj K V x = 0 := by
  let _ : Module Kᵐᵒᵖ V := Module.compHom _ ((RingHom.id K).fromOpposite mul_comm)
  have _ : IsCentralScalar K V := ⟨fun _ _ => rfl⟩
  have hpow : ∀ (d : ℕ), 2 ≤ d →
      ∀ v ∈ (LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V)) ^ d,
        ExteriorAlgebra.toTrivSqZeroExt v = 0 := by
    intro d hd v hv
    induction hv using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      omega
    | add u₁ u₂ _ _ _ ih₁ ih₂ =>
      rw [map_add, ih₁ hd, ih₂ hd, add_zero]
    | mem_mul u₁ hu₁ n v₁ hv₁ _ =>
      obtain ⟨w₁, rfl⟩ := hu₁
      rcases n with _ | n
      · omega
      · rw [pow_succ'] at hv₁
        refine Submodule.mul_induction_on hv₁ ?_ ?_
        · intro a ha b _
          obtain ⟨w₂, rfl⟩ := ha
          rw [← mul_assoc, map_mul, map_mul, ExteriorAlgebra.toTrivSqZeroExt_ι,
            ExteriorAlgebra.toTrivSqZeroExt_ι, TrivSqZeroExt.inr_mul_inr, zero_mul]
        · intro a b ha hb
          rw [mul_add, map_add, ha, hb, add_zero]
  have htriv : ∀ y ∈ ⨆ (i : ℕ) (_ : 2 ≤ i), exteriorGrade K V i,
      ExteriorAlgebra.toTrivSqZeroExt y = 0 := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem i u hu =>
      induction hu using Submodule.iSup_induction' with
      | mem h2i v hv => exact hpow i h2i v hv
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  have hx' : x ∈ ⨆ (i : ℕ) (_ : 2 ≤ i), exteriorGrade K V i := by
    rwa [← exteriorIdealFiltration_restrictScalars_eq_iSup]
  change (TrivSqZeroExt.sndHom K V) (ExteriorAlgebra.toTrivSqZeroExt x) = 0
  rw [htriv x hx', map_zero]

/-- For every `x ∈ exteriorMaximalIdeal K V`, `x - ι (gradeOneProj K V x)` lies in `M^2`. -/
theorem sub_ι_gradeOneProj_mem_filtration_two {x : ExteriorAlgebra K V}
    (hx : x ∈ exteriorMaximalIdeal K V) :
    x - ExteriorAlgebra.ι K (gradeOneProj K V x) ∈ exteriorIdealFiltration K V 2 := by
  have hadd : ∀ u₁ u₂ : ExteriorAlgebra K V,
      u₁ - ExteriorAlgebra.ι K (gradeOneProj K V u₁) ∈ exteriorIdealFiltration K V 2 →
      u₂ - ExteriorAlgebra.ι K (gradeOneProj K V u₂) ∈ exteriorIdealFiltration K V 2 →
      (u₁ + u₂) - ExteriorAlgebra.ι K (gradeOneProj K V (u₁ + u₂)) ∈
        exteriorIdealFiltration K V 2 := by
    intro u₁ u₂ ih₁ ih₂
    have h : (u₁ + u₂) - ExteriorAlgebra.ι K (gradeOneProj K V (u₁ + u₂)) =
        (u₁ - ExteriorAlgebra.ι K (gradeOneProj K V u₁)) +
          (u₂ - ExteriorAlgebra.ι K (gradeOneProj K V u₂)) := by
      simp only [map_add]; abel
    rw [h]; exact Ideal.add_mem _ ih₁ ih₂
  have hsub : ∀ y ∈ ⨆ (i : ℕ) (_ : 1 ≤ i), exteriorGrade K V i,
      y - ExteriorAlgebra.ι K (gradeOneProj K V y) ∈ exteriorIdealFiltration K V 2 := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem i u hu =>
      induction hu using Submodule.iSup_induction' with
      | mem h1i v hv =>
        rcases eq_or_lt_of_le h1i with rfl | h2i
        · rw [exteriorGrade_one_eq_range_ι] at hv; obtain ⟨w, rfl⟩ := hv; simp
        · have hfilt : v ∈ exteriorIdealFiltration K V 2 :=
            exteriorGrade_le_exteriorIdealFiltration K V h2i hv
          rw [gradeOneProj_eq_zero_of_mem_filtration_two hfilt, map_zero, sub_zero]; exact hfilt
      | zero => simp
      | add u₁ u₂ _ _ ih₁ ih₂ => exact hadd u₁ u₂ ih₁ ih₂
    | zero => simp
    | add u₁ u₂ _ _ ih₁ ih₂ => exact hadd u₁ u₂ ih₁ ih₂
  have hx' : x ∈ ⨆ (i : ℕ) (_ : 1 ≤ i), exteriorGrade K V i := by
    rwa [← exteriorMaximalIdeal_restrictScalars_eq_iSup]
  exact hsub x hx'

variable (K V)

/-- Multiplicative extension of `GL(V)` (`V ≃ₗ[K] V`) to grade-preserving algebra automorphisms
of `ExteriorAlgebra K V`. -/
def glToAut : (V ≃ₗ[K] V) →* (ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) where
  toFun τ :=
    AlgEquiv.ofAlgHom (ExteriorAlgebra.map τ.toLinearMap) (ExteriorAlgebra.map τ.symm.toLinearMap)
      (by ext v; simp) (by ext v; simp)
  map_one' := by
    ext x; induction x using ExteriorAlgebra.induction with
    | algebraMap r => simp
    | ι v => simp [AlgEquiv.ofAlgHom_apply]
    | mul a b iha ihb => simp only [map_mul, iha, ihb]
    | add a b iha ihb => simp only [map_add, iha, ihb]
  map_mul' τ₁ τ₂ := by
    ext x; induction x using ExteriorAlgebra.induction with
    | algebraMap r => simp
    | ι v => simp [AlgEquiv.ofAlgHom_apply]
    | mul a b iha ihb => simp only [map_mul, iha, ihb]
    | add a b iha ihb => simp only [map_add, iha, ihb]

@[simp]
theorem glToAut_apply_ι (τ : V ≃ₗ[K] V) (v : V) :
    glToAut K V τ (ExteriorAlgebra.ι K v) = ExteriorAlgebra.ι K (τ v) :=
  ExteriorAlgebra.map_apply_ι τ.toLinearMap v

@[simp]
theorem glToAut_symm_apply_ι (τ : V ≃ₗ[K] V) (v : V) :
    (glToAut K V τ).symm (ExteriorAlgebra.ι K v) = ExteriorAlgebra.ι K (τ.symm v) :=
  ExteriorAlgebra.map_apply_ι τ.symm.toLinearMap v

/-- Every automorphism in the image of `glToAut` preserves every homogeneous grade `A_k`. -/
theorem glToAut_preserves_grade (τ : V ≃ₗ[K] V) (k : ℕ) {x : ExteriorAlgebra K V}
    (hx : x ∈ exteriorGrade K V k) :
    glToAut K V τ x ∈ exteriorGrade K V k := by
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι K : V →ₗ[K] ExteriorAlgebra K V)) ^ k at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgEquiv.commutes]
    exact Submodule.mem_one.mpr ⟨r, rfl⟩
  | add u v _ _ _ ihu ihv =>
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  | mem_mul u hu n v _ ihv =>
    obtain ⟨w, rfl⟩ := hu
    rw [map_mul, glToAut_apply_ι]
    have hmul := exteriorGrade_mul_mem K V
      (by rw [exteriorGrade_one_eq_range_ι]; exact ⟨τ w, rfl⟩) ihv
    rwa [Nat.add_comm 1 n] at hmul

private lemma gradeOneProj_comp_aut_comp_ι
    (σ τ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) (v : V) :
    gradeOneProj K V (σ (τ (ExteriorAlgebra.ι K v))) =
      gradeOneProj K V
        (σ (ExteriorAlgebra.ι K (gradeOneProj K V (τ (ExteriorAlgebra.ι K v))))) := by
  have hmem1 : τ (ExteriorAlgebra.ι K v) ∈ exteriorMaximalIdeal K V := by
    rw [← exteriorIdealFiltration_one, aut_mem_idealFiltration_iff, exteriorIdealFiltration_one]
    simp
  have hdiff : τ (ExteriorAlgebra.ι K v) -
      ExteriorAlgebra.ι K (gradeOneProj K V (τ (ExteriorAlgebra.ι K v))) ∈
      exteriorIdealFiltration K V 2 :=
    sub_ι_gradeOneProj_mem_filtration_two hmem1
  have hσ : σ (τ (ExteriorAlgebra.ι K v)) -
      σ (ExteriorAlgebra.ι K (gradeOneProj K V (τ (ExteriorAlgebra.ι K v)))) ∈
      exteriorIdealFiltration K V 2 := by
    rw [← map_sub]
    exact (aut_mem_idealFiltration_iff σ 2 _).mpr hdiff
  have h0 := gradeOneProj_eq_zero_of_mem_filtration_two hσ
  rw [map_sub, sub_eq_zero] at h0
  exact h0

/-- Canonical projection `Aut_K(ExteriorAlgebra K V) →* (V ≃ₗ[K] V)` induced by the action on
`M^1 / M^2 ≃ V`. -/
@[expose]
def autToGL :
    (ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) →* (V ≃ₗ[K] V) where
  toFun σ :=
    { toFun := fun v => gradeOneProj K V (σ (ExteriorAlgebra.ι K v))
      invFun := fun v => gradeOneProj K V (σ.symm (ExteriorAlgebra.ι K v))
      map_add' := fun u v => by simp
      map_smul' := fun c v => by simp
      left_inv := fun v => by
        dsimp only
        rw [← gradeOneProj_comp_aut_comp_ι K V σ.symm σ v]
        simp
      right_inv := fun v => by
        dsimp only
        rw [← gradeOneProj_comp_aut_comp_ι K V σ σ.symm v]
        simp }
  map_one' := by
    ext v
    simp
  map_mul' σ τ := by
    ext v
    exact gradeOneProj_comp_aut_comp_ι K V σ τ v

@[simp]
theorem autToGL_apply
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) (v : V) :
    autToGL K V σ v = gradeOneProj K V (σ (ExteriorAlgebra.ι K v)) :=
  rfl

@[simp]
theorem autToGL_symm_apply
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) (v : V) :
    (autToGL K V σ).symm v = gradeOneProj K V (σ.symm (ExteriorAlgebra.ι K v)) :=
  rfl

@[simp]
theorem autToGL_comp_glToAut :
    (autToGL K V).comp (glToAut K V) = MonoidHom.id (V ≃ₗ[K] V) := by
  ext τ v
  simp

@[simp]
theorem autToGL_glToAut (τ : V ≃ₗ[K] V) :
    autToGL K V (glToAut K V τ) = τ := by
  ext v
  simp

theorem autToGL_surjective :
    Function.Surjective (autToGL K V) :=
  fun τ => ⟨glToAut K V τ, autToGL_glToAut K V τ⟩

theorem glToAut_injective :
    Function.Injective (glToAut K V) :=
  Function.LeftInverse.injective (autToGL_glToAut K V)

/-- The normal subgroup `N = ker(autToGL)` of automorphisms acting trivially on `M^1 / M^2`. -/
@[expose]
def higherOrderAutSubgroup :
    Subgroup (ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) :=
  (autToGL K V).ker

theorem mem_higherOrderAutSubgroup_iff
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) :
    σ ∈ higherOrderAutSubgroup K V ↔
      ∀ v : V, gradeOneProj K V (σ (ExteriorAlgebra.ι K v)) = v :=
  LinearEquiv.ext_iff

/-- Elements of `higherOrderAutSubgroup K V` send every generator `ι K v` to `ι K v + u(v)` with
`u(v) ∈ M^2`. -/
theorem mem_higherOrderAutSubgroup_iff_sub_mem_filtration_two
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) :
    σ ∈ higherOrderAutSubgroup K V ↔
      ∀ v : V, σ (ExteriorAlgebra.ι K v) - ExteriorAlgebra.ι K v ∈
        exteriorIdealFiltration K V 2 := by
  rw [mem_higherOrderAutSubgroup_iff]
  refine ⟨fun h v => ?_, fun h v => ?_⟩
  · have hmem1 : σ (ExteriorAlgebra.ι K v) ∈ exteriorMaximalIdeal K V := by
      rw [← exteriorIdealFiltration_one, aut_mem_idealFiltration_iff, exteriorIdealFiltration_one]
      simp
    have hdiff := sub_ι_gradeOneProj_mem_filtration_two hmem1
    rwa [h v] at hdiff
  · have h0 := gradeOneProj_eq_zero_of_mem_filtration_two (h v)
    rw [map_sub, gradeOneProj_ι, sub_eq_zero] at h0
    exact h0

theorem higherOrderAutSubgroup_normal :
    (higherOrderAutSubgroup K V).Normal :=
  MonoidHom.normal_ker _

/-- The split short exact sequence `1 → N → Aut_K(ExteriorAlgebra K V) → GL(V) → 1`. -/
theorem aut_short_exact_sequence :
    Function.Injective (higherOrderAutSubgroup K V).subtype ∧
      Function.Surjective (autToGL K V) ∧
      MonoidHom.range (higherOrderAutSubgroup K V).subtype = (autToGL K V).ker :=
  ⟨Subgroup.subtype_injective _, autToGL_surjective K V, Subgroup.range_subtype _⟩

/-- Unique factorization `σ = n * glToAut K V τ` with `n ∈ N` and `τ ∈ GL(V)`. -/
theorem aut_unique_decomposition
    (σ : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) :
    ∃! p : higherOrderAutSubgroup K V × (V ≃ₗ[K] V),
      σ = (p.1 : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) * glToAut K V p.2 := by
  refine ⟨⟨⟨σ * (glToAut K V (autToGL K V σ))⁻¹, ?_⟩, autToGL K V σ⟩, ?_, ?_⟩
  · exact MonoidHom.mem_ker.mpr (by simp)
  · simp
  · rintro ⟨⟨n, hn⟩, τ⟩ hσ
    have hτ : autToGL K V σ = τ := by
      rw [hσ, map_mul, (MonoidHom.mem_ker.mp hn), one_mul, autToGL_glToAut]
    subst hτ
    have hn_eq : n = σ * (glToAut K V (autToGL K V σ))⁻¹ :=
      eq_mul_inv_of_mul_eq hσ.symm
    subst hn_eq
    rfl

/-- Conjugation action `(V ≃ₗ[K] V) →* MulAut (higherOrderAutSubgroup K V)` via `glToAut`. -/
def autConjAction :
    (V ≃ₗ[K] V) →* MulAut (higherOrderAutSubgroup K V) where
  toFun τ :=
    { toFun := fun n =>
        ⟨glToAut K V τ * n.1 * (glToAut K V τ)⁻¹,
          (higherOrderAutSubgroup_normal K V).conj_mem n.1 n.2 (glToAut K V τ)⟩
      invFun := fun n =>
        ⟨(glToAut K V τ)⁻¹ * n.1 * glToAut K V τ, by
          simpa using (higherOrderAutSubgroup_normal K V).conj_mem n.1 n.2 (glToAut K V τ)⁻¹⟩
      left_inv := fun n => Subtype.ext (by group)
      right_inv := fun n => Subtype.ext (by group)
      map_mul' := fun n₁ n₂ => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := by ext ⟨n, hn⟩; simp
  map_mul' τ₁ τ₂ := by ext ⟨n, hn⟩; simp [mul_assoc]

/-- Semidirect product decomposition `Aut_K(ExteriorAlgebra K V) ≃* N ⋊ GL(V)`. -/
def autEquivSemidirectProduct :
    (ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) ≃*
      (higherOrderAutSubgroup K V ⋊[autConjAction K V] (V ≃ₗ[K] V)) where
  toFun σ :=
    ⟨⟨σ * (glToAut K V (autToGL K V σ))⁻¹, MonoidHom.mem_ker.mpr (by simp)⟩,
      autToGL K V σ⟩
  invFun p := (p.1 : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) * glToAut K V p.2
  left_inv σ := by simp
  right_inv p := by
    have hp1 : autToGL K V (p.1 : ExteriorAlgebra K V ≃ₐ[K] ExteriorAlgebra K V) = 1 := p.1.2
    ext <;> simp [hp1]
  map_mul' σ₁ σ₂ := by
    refine SemidirectProduct.ext (Subtype.ext ?_) (by simp)
    dsimp only [SemidirectProduct.mul_left, autConjAction]
    simp only [Subgroup.coe_mul, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk,
      Equiv.coe_fn_mk, map_mul]
    group

/-- The 3-cycle permutation `(0 1 2)` on `Fin n` for `3 ≤ n`. -/
def threeCyclePerm {n : ℕ} (hn : 3 ≤ n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩

/-- Grade-preserving linear automorphism of `Fin n → K` (`3 ≤ n`) cycling the first three basis
vectors `e 0 ↦ e 1 ↦ e 2 ↦ e 0` and fixing `e i` for `i ≥ 3`. -/
def threeCycleBasisLinearEquiv {n : ℕ} (hn : 3 ≤ n) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  LinearEquiv.piCongrLeft' K (fun _ : Fin n => K) (threeCyclePerm hn)

theorem threeCycleBasisLinearEquiv_apply_basisFun {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    threeCycleBasisLinearEquiv K hn (Pi.basisFun K (Fin n) i) =
      Pi.basisFun K (Fin n) (threeCyclePerm hn i) := by
  ext j
  rw [threeCycleBasisLinearEquiv, LinearEquiv.piCongrLeft'_apply]
  simp only [Pi.basisFun_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- The grade-preserving algebra automorphism of `ExteriorAlgebra K (Fin n → K)` induced by
`threeCycleBasisLinearEquiv`. -/
@[expose]
def threeCycleBasisAut {n : ℕ} (hn : 3 ≤ n) :
    ExteriorAlgebra K (Fin n → K) ≃ₐ[K] ExteriorAlgebra K (Fin n → K) :=
  glToAut K (Fin n → K) (threeCycleBasisLinearEquiv K hn)

theorem threeCycleBasisAut_eq_glToAut {n : ℕ} (hn : 3 ≤ n) :
    threeCycleBasisAut K hn = glToAut K (Fin n → K) (threeCycleBasisLinearEquiv K hn) :=
  rfl

theorem threeCycleBasisAut_apply_ι_cases {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    let e := Pi.basisFun K (Fin n)
    threeCycleBasisAut K hn (ExteriorAlgebra.ι K (e i)) =
      if i.val = 0 then ExteriorAlgebra.ι K (e ⟨1, by omega⟩)
      else if i.val = 1 then ExteriorAlgebra.ι K (e ⟨2, by omega⟩)
      else if i.val = 2 then ExteriorAlgebra.ι K (e ⟨0, by omega⟩)
      else ExteriorAlgebra.ι K (e i) := by
  intro e
  rw [threeCycleBasisAut_eq_glToAut, glToAut_apply_ι, threeCycleBasisLinearEquiv_apply_basisFun]
  have hperm : threeCyclePerm hn i =
      if i.val = 0 then ⟨1, by omega⟩ else if i.val = 1 then ⟨2, by omega⟩
      else if i.val = 2 then ⟨0, by omega⟩ else i := by
    ext
    simp only [threeCyclePerm, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> first | rfl | (dsimp only at *; done) | (dsimp only at *; omega)
  rw [hperm]; split_ifs <;> rfl

theorem threeCycleBasisAut_preserves_grade {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {x : ExteriorAlgebra K (Fin n → K)} (hx : x ∈ exteriorGrade K (Fin n → K) k) :
    threeCycleBasisAut K hn x ∈ exteriorGrade K (Fin n → K) k :=
  glToAut_preserves_grade K (Fin n → K) (threeCycleBasisLinearEquiv K hn) k hx

end ShortExactSequenceAndSemidirectProduct

section InnerDerivationsAndExponentials

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma decompose_even_odd (x : ExteriorAlgebra R M) :
    ∃ (sEven sOdd : Finset ℕ) (f : ℕ → ExteriorAlgebra R M),
      (∀ k ∈ sEven, Even k ∧ f k ∈ exteriorGrade R M k) ∧
      (∀ k ∈ sOdd, Odd k ∧ f k ∈ exteriorGrade R M k) ∧
      (∑ k ∈ sEven, f k) ∈ (exteriorEven R M).toSubmodule ∧
      (∑ k ∈ sOdd, f k) ∈ exteriorOdd R M ∧
      (∑ k ∈ sEven, f k) + (∑ k ∈ sOdd, f k) = x := by
  classical
  let d := DirectSum.decompose (exteriorGrade R M) x
  refine ⟨d.support.filter Even, d.support.filter (fun k => ¬ Even k),
    fun k => (d k : ExteriorAlgebra R M), ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; exact ⟨(Finset.mem_filter.mp hk).2, (d k).2⟩
  · intro k hk; exact ⟨Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2, (d k).2⟩
  · refine Submodule.sum_mem _ fun k hk => ?_
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hk).2
    have hk' : k = 2 * i := by omega
    exact exteriorGrade_two_mul_le_exteriorEven R M i (hk' ▸ (d k).2)
  · refine Submodule.sum_mem _ fun k hk => ?_
    obtain ⟨i, hi⟩ := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
    exact exteriorGrade_two_mul_add_one_le_exteriorOdd R M i (hi ▸ (d k).2)
  · exact (Finset.sum_filter_add_sum_filter_not d.support Even
      (fun k => (d k : ExteriorAlgebra R M))).trans
      (DirectSum.sum_support_decompose (exteriorGrade R M) x)

private lemma exteriorOdd_eq_sum_odd_grades {a : ExteriorAlgebra R M} (ha : a ∈ exteriorOdd R M) :
    ∃ (s : Finset ℕ) (f : ℕ → ExteriorAlgebra R M),
      (∀ k ∈ s, Odd k ∧ f k ∈ exteriorGrade R M k) ∧ a = ∑ k ∈ s, f k := by
  obtain ⟨sEven, sOdd, f, _, hOdd, haEven_mem, haOdd_mem, hsplit⟩ := decompose_even_odd a
  have haEven_odd : (∑ k ∈ sEven, f k) ∈ exteriorOdd R M := by
    rw [eq_sub_of_add_eq hsplit]; exact Submodule.sub_mem _ ha haOdd_mem
  have haEven_zero : (∑ k ∈ sEven, f k) = 0 :=
    Submodule.disjoint_def.mp
      (exteriorEven_disjoint_exteriorOdd R M) _ haEven_mem haEven_odd
  refine ⟨sOdd, f, hOdd, ?_⟩
  rw [← hsplit, haEven_zero, zero_add]

private lemma exteriorEven_eq_sum_even_grades {x : ExteriorAlgebra R M}
    (hx : x ∈ exteriorEven R M) :
    ∃ (s : Finset ℕ) (f : ℕ → ExteriorAlgebra R M),
      (∀ k ∈ s, Even k ∧ f k ∈ exteriorGrade R M k) ∧ x = ∑ k ∈ s, f k := by
  obtain ⟨sEven, sOdd, f, hEven, _, hxEven_mem, hxOdd_mem, hsplit⟩ := decompose_even_odd x
  have hxOdd_even : (∑ k ∈ sOdd, f k) ∈ (exteriorEven R M).toSubmodule := by
    rw [eq_sub_of_add_eq' hsplit]; exact Submodule.sub_mem _ hx hxEven_mem
  have hxOdd_zero : (∑ k ∈ sOdd, f k) = 0 :=
    Submodule.disjoint_def.mp
      (exteriorEven_disjoint_exteriorOdd R M) _ hxOdd_even hxOdd_mem
  refine ⟨sEven, f, hEven, ?_⟩
  rw [← hsplit, hxOdd_zero, add_zero]

/-- Every odd element commutes with every even element, so `D_a(x) = 0` for `a ∈ A_{odd}` and
`x ∈ A_{even}`. -/
theorem innerDerivation_eq_zero_of_odd_of_even {a x : ExteriorAlgebra R M}
    (ha : a ∈ exteriorOdd R M) (hx : x ∈ exteriorEven R M) :
    TauCeti.BimoduleDerivation.innerDerivation R a x = 0 := by
  obtain ⟨sa, fa, hfa, rfl⟩ := exteriorOdd_eq_sum_odd_grades ha
  obtain ⟨sx, fx, hfx, rfl⟩ := exteriorEven_eq_sum_even_grades hx
  rw [map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp only [TauCeti.BimoduleDerivation.innerDerivation_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [graded_mul_comm (hfa k hk).2 (hfx l hl).2]
  have hev : Even (k * l) := (hfx l hl).1.mul_left k
  rw [hev.neg_one_pow, one_smul, sub_self]

/-- Any two odd elements anti-commute: `a * b + b * a = 0` for `a, b ∈ exteriorOdd R M`. -/
theorem exteriorOdd_antiComm {a b : ExteriorAlgebra R M}
    (ha : a ∈ exteriorOdd R M) (hb : b ∈ exteriorOdd R M) :
    a * b + b * a = 0 := by
  obtain ⟨sa, fa, hfa, rfl⟩ := exteriorOdd_eq_sum_odd_grades ha
  obtain ⟨sb, fb, hfb, rfl⟩ := exteriorOdd_eq_sum_odd_grades hb
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := sb) (t := sa), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [graded_mul_comm (hfa k hk).2 (hfb l hl).2]
  have hodd : Odd (k * l) := (hfa k hk).1.mul (hfb l hl).1
  rw [hodd.neg_one_pow, neg_one_smul, neg_add_cancel]

/-- For `a ∈ exteriorOdd R M` and any `x : ExteriorAlgebra R M`, `D_a(x)` lies in
`exteriorEven R M`. -/
theorem innerDerivation_mem_exteriorEven_of_odd {a : ExteriorAlgebra R M}
    (ha : a ∈ exteriorOdd R M) (x : ExteriorAlgebra R M) :
    TauCeti.BimoduleDerivation.innerDerivation R a x ∈ exteriorEven R M := by
  have hx : x ∈ (exteriorEven R M).toSubmodule ⊔ exteriorOdd R M := by
    rw [exteriorEven_sup_exteriorOdd]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at hx
  obtain ⟨xe, hxe, xo, hxo, rfl⟩ := hx
  rw [map_add, innerDerivation_eq_zero_of_odd_of_even ha hxe, zero_add,
    TauCeti.BimoduleDerivation.innerDerivation_apply]
  exact Subalgebra.sub_mem _ (exteriorOdd_mul_exteriorOdd_mem R M ha hxo)
    (exteriorOdd_mul_exteriorOdd_mem R M hxo ha)

/-- Composition of two odd inner derivations vanishes identically: `D_a (D_b x) = 0`. -/
theorem innerDerivation_comp_innerDerivation_eq_zero {a b : ExteriorAlgebra R M}
    (ha : a ∈ exteriorOdd R M) (hb : b ∈ exteriorOdd R M) (x : ExteriorAlgebra R M) :
    TauCeti.BimoduleDerivation.innerDerivation R a
        (TauCeti.BimoduleDerivation.innerDerivation R b x) = 0 :=
  innerDerivation_eq_zero_of_odd_of_even ha (innerDerivation_mem_exteriorEven_of_odd hb x)

/-- Every odd inner derivation has square zero: `D_a (D_a x) = 0`. -/
theorem innerDerivation_sq_eq_zero {a : ExteriorAlgebra R M}
    (ha : a ∈ exteriorOdd R M) (x : ExteriorAlgebra R M) :
    TauCeti.BimoduleDerivation.innerDerivation R a
        (TauCeti.BimoduleDerivation.innerDerivation R a x) = 0 :=
  innerDerivation_comp_innerDerivation_eq_zero ha ha x

private lemma homogeneous_odd_mul_self_eq_zero {i : ℕ} {u : ExteriorAlgebra R M}
    (hu : u ∈ exteriorGrade R M (2 * i + 1)) :
    u * u = 0 := by
  have hu' : u ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) *
      (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^ (2 * i) := by
    change u ∈ (LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] ExteriorAlgebra R M)) ^
      (2 * i + 1) at hu
    rwa [pow_succ'] at hu
  suffices h : u ∈ exteriorGrade R M (2 * i + 1) ∧ u * u = 0 from h.2
  refine Submodule.mul_induction_on hu' ?_ ?_
  · intro x hx y hy
    obtain ⟨m, rfl⟩ := hx
    have h1 : ExteriorAlgebra.ι R m ∈ exteriorGrade R M 1 := by
      rw [exteriorGrade_one_eq_range_ι]; exact ⟨m, rfl⟩
    have hcomm := graded_mul_comm h1 hy
    have heven : (-1 : R) ^ (1 * (2 * i)) = 1 := by
      rw [Even.neg_one_pow]; exact ⟨i, by ring⟩
    rw [heven, one_smul] at hcomm
    refine ⟨?_, ?_⟩
    · have hmul := exteriorGrade_mul_mem R M h1 hy
      rwa [Nat.add_comm 1 (2 * i)] at hmul
    · calc
        (ExteriorAlgebra.ι R m * y) * (ExteriorAlgebra.ι R m * y)
          = ExteriorAlgebra.ι R m * ((y * ExteriorAlgebra.ι R m) * y) := by simp only [mul_assoc]
        _ = (ExteriorAlgebra.ι R m * ExteriorAlgebra.ι R m) * (y * y) := by
            rw [← hcomm]; simp only [mul_assoc]
        _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul]
  · intro u₁ u₂ ih₁ ih₂
    refine ⟨Submodule.add_mem _ ih₁.1 ih₂.1, ?_⟩
    have hanti := exteriorOdd_antiComm
      (exteriorGrade_two_mul_add_one_le_exteriorOdd R M i ih₁.1)
      (exteriorGrade_two_mul_add_one_le_exteriorOdd R M i ih₂.1)
    rw [add_mul, mul_add, mul_add, ← add_assoc, add_assoc (u₁ * u₁), hanti, add_zero, ih₁.2,
      ih₂.2, add_zero]

/-- Every odd element `a ∈ exteriorOdd R M` satisfies `a * a = 0`. -/
theorem exteriorOdd_mul_self_eq_zero {a : ExteriorAlgebra R M} (ha : a ∈ exteriorOdd R M) :
    a * a = 0 := by
  obtain ⟨s, f, hf, rfl⟩ := exteriorOdd_eq_sum_odd_grades ha
  have hsum : ∀ t : Finset ℕ, (∀ k ∈ t, Odd k ∧ f k ∈ exteriorGrade R M k) →
      (∑ k ∈ t, f k) * (∑ k ∈ t, f k) = 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hkt ih =>
      rw [Finset.sum_insert hkt]
      obtain ⟨⟨i, hi⟩, hfk⟩ := ht k (Finset.mem_insert_self k t)
      have hfk' : f k ∈ exteriorGrade R M (2 * i + 1) := hi ▸ hfk
      have hsum_odd : (∑ j ∈ t, f j) ∈ exteriorOdd R M := by
        refine Submodule.sum_mem _ fun j hj => ?_
        obtain ⟨⟨m, hm⟩, hfj⟩ := ht j (Finset.mem_insert_of_mem hj)
        exact exteriorGrade_two_mul_add_one_le_exteriorOdd R M m (hm ▸ hfj)
      have hanti := exteriorOdd_antiComm
        (exteriorGrade_two_mul_add_one_le_exteriorOdd R M i hfk') hsum_odd
      have hfk_sq : f k * f k = 0 := homogeneous_odd_mul_self_eq_zero hfk'
      have ht_sq : (∑ j ∈ t, f j) * (∑ j ∈ t, f j) = 0 :=
        ih fun j hj => ht j (Finset.mem_insert_of_mem hj)
      rw [add_mul, mul_add, mul_add, ← add_assoc, add_assoc (f k * f k), hanti, add_zero,
        hfk_sq, ht_sq, add_zero]
  exact hsum s hf

/-- For `a ∈ exteriorOdd R M` and any `x, y : ExteriorAlgebra R M`,
`D_a(x) * D_a(y) = 0`. -/
theorem innerDerivation_mul_innerDerivation_eq_zero {a : ExteriorAlgebra R M}
    (ha : a ∈ exteriorOdd R M) (x y : ExteriorAlgebra R M) :
    TauCeti.BimoduleDerivation.innerDerivation R a x *
      TauCeti.BimoduleDerivation.innerDerivation R a y = 0 := by
  have hx : x ∈ (exteriorEven R M).toSubmodule ⊔ exteriorOdd R M := by
    rw [exteriorEven_sup_exteriorOdd]; exact Submodule.mem_top
  have hy : y ∈ (exteriorEven R M).toSubmodule ⊔ exteriorOdd R M := by
    rw [exteriorEven_sup_exteriorOdd]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at hx hy
  obtain ⟨xe, hxe, xo, hxo, rfl⟩ := hx
  obtain ⟨ye, hye, yo, hyo, rfl⟩ := hy
  have hDx : TauCeti.BimoduleDerivation.innerDerivation R a (xe + xo) = (2 : R) • (a * xo) := by
    rw [map_add, innerDerivation_eq_zero_of_odd_of_even ha hxe, zero_add,
      TauCeti.BimoduleDerivation.innerDerivation_apply,
      eq_neg_of_add_eq_zero_right (exteriorOdd_antiComm ha hxo), sub_neg_eq_add, two_smul]
  have hDy : TauCeti.BimoduleDerivation.innerDerivation R a (ye + yo) = (2 : R) • (a * yo) := by
    rw [map_add, innerDerivation_eq_zero_of_odd_of_even ha hye, zero_add,
      TauCeti.BimoduleDerivation.innerDerivation_apply,
      eq_neg_of_add_eq_zero_right (exteriorOdd_antiComm ha hyo), sub_neg_eq_add, two_smul]
  have hxo_a : xo * a = -(a * xo) := eq_neg_of_add_eq_zero_right (exteriorOdd_antiComm ha hxo)
  have hprod : (a * xo) * (a * yo) = 0 := by
    calc
      (a * xo) * (a * yo) = a * ((xo * a) * yo) := by simp only [mul_assoc]
      _ = -((a * a) * (xo * yo)) := by rw [hxo_a, neg_mul, mul_neg]; simp only [mul_assoc]
      _ = 0 := by rw [exteriorOdd_mul_self_eq_zero ha, zero_mul, neg_zero]
  rw [hDx, hDy, smul_mul_assoc, mul_smul_comm, hprod, smul_zero, smul_zero]

variable (R M)

/-- The exponential automorphism `exp(D_a)` associated to an odd element
`a ∈ exteriorOdd R M`. Because `D_a^2 = 0`, the formal exponential series `∑_{k ≥ 0} D_a^k / k!`
truncates to `1 + D_a`, which defines an `R`-algebra automorphism over any commutative ring `R`. -/
@[expose]
def expInnerDerivation (a : ExteriorAlgebra R M) (ha : a ∈ exteriorOdd R M) :
    ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M where
  toFun x := x + TauCeti.BimoduleDerivation.innerDerivation R a x
  invFun x := x - TauCeti.BimoduleDerivation.innerDerivation R a x
  left_inv x := by
    dsimp only
    rw [map_add, innerDerivation_sq_eq_zero ha, add_zero, add_sub_cancel_right]
  right_inv x := by
    dsimp only
    rw [map_sub, innerDerivation_sq_eq_zero ha, sub_zero, sub_add_cancel]
  map_mul' x y := by
    rw [TauCeti.BimoduleDerivation.leibniz_mul, add_mul, mul_add, mul_add,
      innerDerivation_mul_innerDerivation_eq_zero ha x y, add_zero]
    abel
  map_add' x y := by simp only [map_add]; abel
  commutes' r := by
    rw [(TauCeti.BimoduleDerivation.innerDerivation R a).map_algebraMap r, add_zero]

@[simp]
theorem expInnerDerivation_apply (a : ExteriorAlgebra R M) (ha : a ∈ exteriorOdd R M)
    (x : ExteriorAlgebra R M) :
    expInnerDerivation R M a ha x =
      x + TauCeti.BimoduleDerivation.innerDerivation R a x :=
  rfl

@[simp]
theorem expInnerDerivation_symm_apply (a : ExteriorAlgebra R M) (ha : a ∈ exteriorOdd R M)
    (x : ExteriorAlgebra R M) :
    (expInnerDerivation R M a ha).symm x =
      x - TauCeti.BimoduleDerivation.innerDerivation R a x :=
  rfl

variable {R M}

/-- Exponentials of odd inner derivations commute and satisfy
`exp(D_a) * exp(D_b) = exp(D_{a+b})`. -/
theorem expInnerDerivation_mul {a b : ExteriorAlgebra R M}
    (ha : a ∈ exteriorOdd R M) (hb : b ∈ exteriorOdd R M) :
    expInnerDerivation R M a ha * expInnerDerivation R M b hb =
      expInnerDerivation R M (a + b) (Submodule.add_mem _ ha hb) := by
  ext x
  simp only [AlgEquiv.mul_apply, expInnerDerivation_apply, map_add]
  rw [innerDerivation_comp_innerDerivation_eq_zero ha hb x, add_zero]
  simp only [TauCeti.BimoduleDerivation.innerDerivation_apply, add_mul, mul_add]
  abel

theorem expInnerDerivation_comm {a b : ExteriorAlgebra R M}
    (ha : a ∈ exteriorOdd R M) (hb : b ∈ exteriorOdd R M) :
    expInnerDerivation R M a ha * expInnerDerivation R M b hb =
      expInnerDerivation R M b hb * expInnerDerivation R M a ha := by
  rw [expInnerDerivation_mul, expInnerDerivation_mul]
  congr 1
  exact add_comm a b

/-- Every exponential automorphism `exp(D_a)` (`a ∈ A_{odd}`) belongs to the normal subgroup
`higherOrderAutSubgroup K V`. -/
theorem expInnerDerivation_mem_higherOrderAutSubgroup {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {a : ExteriorAlgebra K V} (ha : a ∈ exteriorOdd K V) :
    expInnerDerivation K V a ha ∈ higherOrderAutSubgroup K V := by
  rw [mem_higherOrderAutSubgroup_iff_sub_mem_filtration_two]
  intro v
  have ha_max : a ∈ exteriorMaximalIdeal K V := by
    obtain ⟨s, f, hf, rfl⟩ := exteriorOdd_eq_sum_odd_grades ha
    exact Submodule.sum_mem _ fun k hk =>
      exteriorGrade_le_exteriorMaximalIdeal K V (by obtain ⟨⟨i, hi⟩, _⟩ := hf k hk; omega)
        (hf k hk).2
  have hv_max : ExteriorAlgebra.ι K v ∈ exteriorMaximalIdeal K V := by simp
  have hpow2 :
      exteriorIdealFiltration K V 2 = exteriorMaximalIdeal K V * exteriorMaximalIdeal K V := by
    rw [exteriorIdealFiltration, Submodule.pow_succ' _ (by decide), Submodule.pow_one]
  have h1 : a * ExteriorAlgebra.ι K v ∈ exteriorIdealFiltration K V 2 :=
    hpow2 ▸ Ideal.mul_mem_mul ha_max hv_max
  have h2 : ExteriorAlgebra.ι K v * a ∈ exteriorIdealFiltration K V 2 :=
    hpow2 ▸ Ideal.mul_mem_mul hv_max ha_max
  simpa [expInnerDerivation_apply, TauCeti.BimoduleDerivation.innerDerivation_apply] using
    Ideal.sub_mem _ h1 h2

end InnerDerivationsAndExponentials

end Papers.arxiv_2603_09766
