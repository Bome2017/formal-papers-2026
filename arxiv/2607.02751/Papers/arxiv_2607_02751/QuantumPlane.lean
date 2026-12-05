module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.Eigenring
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.FieldTheory.RatFunc.PowerTower

/-!
# Quantum-Plane Skew Polynomial Rings, Central Decomposition, and Prefilters

This module formalizes the quantum-plane skew polynomial ring `R = K(t)[x; σ]` where `K` is a
field containing a primitive `m`-th root of unity `ω` (instantiated in particular to the cyclotomic
field `K = ℚ(ω)` of Section 1), with dilation automorphism `σ(t) = ω t` and center
`C = K(T)[χ]` (`T = t^m`, `χ = x^m`).

We formalize:
- Input normalization (`F_in = λ * f` via an integral representative `F ∈ K[t][x; σ]`),
- **Fact 3.1** (`fact_degrees`) and **Corollary 3.2** (`cor_maxdeg`),
- **Algorithm 4.1** (`algCentral`) and **Proposition 4.2** (`prop_centralcorrect`),
- **Proposition 4.3** (`prop_normprefilter`) via the reduced norm.
-/

public section

namespace Papers.arxiv_2607_02751

open TauCeti
open scoped Polynomial IntermediateField

section GeneralCentralDecomp

noncomputable section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- For a monic irreducible polynomial `π ∈ F[X]`, `π ≠ X` is equivalent to `¬ X ∣ π`. -/
theorem not_X_dvd_iff_ne_X_of_monic_irreducible {π : F[X]} (hM : π.Monic) (hπ : Irreducible π) :
    ¬ Polynomial.X ∣ π ↔ π ≠ Polynomial.X := by
  constructor
  · intro hnd heq; exact hnd (heq ▸ dvd_rfl)
  · intro hne hdvd
    rcases hdvd with ⟨q, hq⟩
    rcases hπ.isUnit_or_isUnit hq with hXu | hqu
    · exact Polynomial.irreducible_X.not_isUnit hXu
    · have hassoc : Associated Polynomial.X π := ⟨hqu.unit, hq.symm⟩
      exact hne (Polynomial.eq_of_monic_of_associated Polynomial.monic_X hM hassoc).symm

/-- Existence of a monic irreducible divisor of a monic non-unit polynomial over a field. -/
private theorem exists_monic_irreducible_dvd {φ : F[X]} (hM : φ.Monic) (hnu : ¬ IsUnit φ) :
    ∃ π : F[X], π.Monic ∧ Irreducible π ∧ π ∣ φ := by
  have hne : φ ≠ 0 := hM.ne_zero
  rcases WfDvdMonoid.exists_irreducible_factor hnu hne with ⟨p, hp_irr, hp_dvd⟩
  have hp0 : p ≠ 0 := hp_irr.ne_zero
  refine ⟨commMonicAssociate p, commMonicAssociate_monic hp0,
    (associated_commMonicAssociate hp0).irreducible_iff.mp hp_irr, ?_⟩
  exact (associated_commMonicAssociate hp0).symm.dvd.trans hp_dvd

/-- Helper for Algorithm 4.1: when `φ = monicBound h f₀` is reducible (not irreducible, `f₀ ≠ 0`,
`0 < degX f₀`) and `π` is a monic irreducible divisor of `φ`, `v = gcrd f₀ (centralEmbed σ m π)`
satisfies `0 < degX v < degX f₀`, `monicBound h v = π`, and `u = rdiv f₀ v` satisfies
`IsMonic u`, `f₀ = u * v`, and `degX u < degX f₀`. -/
private theorem centralDecomp_step {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {f₀ : SkewRing σ} {π : F[X]} (hf₀M : IsMonic f₀)
    (hred : ¬ Irreducible (monicBound h f₀)) (hπM : π.Monic) (hπ_irr : Irreducible π)
    (hπ_dvd : π ∣ monicBound h f₀) :
    let v := gcrd f₀ (centralEmbed σ m π)
    let u := rdiv f₀ v
    IsMonic v ∧ IsMonic u ∧ f₀ = u * v ∧ 0 < degX v ∧ degX v < degX f₀ ∧
      degX u < degX f₀ ∧ monicBound h v = π := by
  intro v u
  have hf₀0 : f₀ ≠ 0 := hf₀M.ne_zero
  have hvM : IsMonic v := gcrd_isMonic (Or.inl hf₀0)
  have hv0 : v ≠ 0 := hvM.ne_zero
  have hvdvd_f₀ : IsRightDvd v f₀ := gcrd_isRightDvd_left f₀ (centralEmbed σ m π)
  have hvdvd_π : IsRightDvd v (centralEmbed σ m π) :=
    gcrd_isRightDvd_right f₀ (centralEmbed σ m π)
  have hrem0 : rrem f₀ v = 0 := (rrem_eq_zero_iff_isRightDvd f₀ hv0).mpr hvdvd_f₀
  have hf₀_eq : f₀ = u * v := by
    have := rdiv_mul_add_rrem f₀ v
    rwa [hrem0, add_zero] at this
  have hu0 : u ≠ 0 := by intro hz; rw [hz, zero_mul] at hf₀_eq; exact hf₀0 hf₀_eq
  have huM : IsMonic u := by
    rw [isMonic_iff]
    have := congrArg lcX hf₀_eq
    rw [hf₀M.lcX_eq_one, lcX_mul, hvM.lcX_eq_one, map_one, mul_one] at this
    exact this.symm
  have hdeg_sum : degX f₀ = degX u + degX v := by
    rw [hf₀_eq, degX_mul hu0 hv0]
  rcases hπ_dvd with ⟨ρ, hρ⟩
  have hφ0 : monicBound h f₀ ≠ 0 := monicBound_ne_zero h hf₀0
  have hρ0 : ρ ≠ 0 := by intro hz; rw [hz, mul_zero] at hρ; exact hφ0 hρ
  have hρ_nu : ¬ IsUnit ρ := by
    intro hρu
    have hassoc : Associated π (monicBound h f₀) := ⟨hρu.unit, hρ.symm⟩
    exact hred (hassoc.irreducible_iff.mp hπ_irr)
  have hπ_lt : π.natDegree < (monicBound h f₀).natDegree := by
    have hρ_pos : 0 < ρ.natDegree := by
      by_contra h0
      have hzd : ρ.natDegree = 0 := by omega
      exact hρ_nu (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hρ0, hzd]; rfl))
    rw [hρ, Polynomial.natDegree_mul hπ_irr.ne_zero hρ0]
    omega
  have hρ_lt : ρ.natDegree < (monicBound h f₀).natDegree := by
    have hπ_pos : 0 < π.natDegree := by
      by_contra h0
      have hzd : π.natDegree = 0 := by omega
      exact hπ_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hπ_irr.ne_zero, hzd]; rfl))
    rw [hρ, Polynomial.natDegree_mul hπ_irr.ne_zero hρ0]
    omega
  have hv_pos : 0 < degX v := by
    by_contra h0
    have hvdeg0 : degX v = 0 := by omega
    have hv1 : v = 1 := eq_one_of_isMonic_of_degX_eq_zero hvM hvdeg0
    rcases exists_leftBezout f₀ (centralEmbed σ m π) with ⟨a, b, hab⟩
    change a * f₀ + b * centralEmbed σ m π = v at hab
    rw [hv1] at hab
    have hρ_mul : IsRightDvd f₀ (centralEmbed σ m ρ) := by
      have hφ_dvd : IsRightDvd f₀ (centralEmbed σ m (monicBound h f₀)) :=
        monicBound_isRightDvd h f₀
      rcases isRightDvd_iff.mp hφ_dvd with ⟨w, hw⟩
      have hcent_ρ := Subring.mem_center_iff.mp (centralEmbed_mem_center h ρ)
      have h1 : centralEmbed σ m ρ =
          (centralEmbed σ m ρ * a + b * w) * f₀ := by
        calc centralEmbed σ m ρ = centralEmbed σ m ρ * 1 := (mul_one _).symm
          _ = centralEmbed σ m ρ * (a * f₀ + b * centralEmbed σ m π) := by rw [← hab]
          _ = centralEmbed σ m ρ * a * f₀ +
                b * (centralEmbed σ m π * centralEmbed σ m ρ) := by
              rw [mul_add, ← mul_assoc, ← mul_assoc, ← hcent_ρ b, mul_assoc b,
                ← map_mul, mul_comm ρ π, map_mul]
          _ = centralEmbed σ m ρ * a * f₀ + b * (w * f₀) := by
              rw [← map_mul, ← hρ, hw]
          _ = (centralEmbed σ m ρ * a + b * w) * f₀ := by rw [add_mul, mul_assoc, mul_assoc]
      exact isRightDvd_iff.mpr ⟨centralEmbed σ m ρ * a + b * w, h1⟩
    have hle := Polynomial.natDegree_le_of_dvd
      (monicBound_dvd_of_central_isRightDvd h hf₀0 hρ_mul) hρ0
    omega
  have hv_lt : degX v < degX f₀ := by
    by_contra hge
    have hveq : degX v = degX f₀ := by omega
    have hudeg0 : degX u = 0 := by omega
    have hu1 : u = 1 := eq_one_of_isMonic_of_degX_eq_zero huM hudeg0
    have hf₀v : f₀ = v := by rw [hf₀_eq, hu1, one_mul]
    have hπ_mul : IsRightDvd f₀ (centralEmbed σ m π) := hf₀v ▸ hvdvd_π
    have hle := Polynomial.natDegree_le_of_dvd
      (monicBound_dvd_of_central_isRightDvd h hf₀0 hπ_mul) hπ_irr.ne_zero
    omega
  have hu_lt : degX u < degX f₀ := by omega
  have hv_bound : monicBound h v = π := by
    have hdvd : monicBound h v ∣ π := monicBound_dvd_of_central_isRightDvd h hv0 hvdvd_π
    have hnu : ¬ IsUnit (monicBound h v) := by
      intro hvu
      have h1 := Polynomial.eq_of_monic_of_associated (monicBound_monic h hv0) Polynomial.monic_one
        (associated_one_iff_isUnit.mpr hvu)
      have := (monicBound_eq_one_iff h hv0).mp h1
      omega
    rcases hdvd with ⟨q, hq⟩
    rcases hπ_irr.isUnit_or_isUnit hq with hvu | hqu
    · exact absurd hvu hnu
    · exact Polynomial.eq_of_monic_of_associated (monicBound_monic h hv0) hπM
        ⟨hqu.unit, by rw [hq]; rfl⟩
  exact ⟨hvM, huM, hf₀_eq, hv_pos, hv_lt, hu_lt, hv_bound⟩

/-- General Algorithm 4.1 (central decomposition stage) on any monic skew polynomial `f ∈ L[x; σ]`
over `IsCyclicFixed F σ m`, terminating by strong recursion on `degX f`. -/
def algCentralGeneral {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    (f : SkewRing σ) : List (SkewRing σ) := by
  classical
  exact if hf : IsMonic f then
    let f₀ := (exists_strip_X f hf).choose
    let ε := (exists_strip_X f hf).choose_spec.choose
    if hf₀1 : f₀ = 1 then
      List.replicate ε (OreExtension.X : SkewRing σ)
    else
      let φ := monicBound h f₀
      if hφ : Irreducible φ then
        [f₀] ++ List.replicate ε (OreExtension.X : SkewRing σ)
      else
        have hspec := (exists_strip_X f hf).choose_spec.choose_spec
        have hf₀M : IsMonic f₀ := hspec.1
        have hf₀_pos : 0 < degX f₀ := by
          by_contra h0
          exact hf₀1 (eq_one_of_isMonic_of_degX_eq_zero hf₀M (by omega))
        have hφ_nu : ¬ IsUnit φ := by
          intro hφu
          have h1 := Polynomial.eq_of_monic_of_associated
            (monicBound_monic h hf₀M.ne_zero) Polynomial.monic_one
            (associated_one_iff_isUnit.mpr hφu)
          have := (monicBound_eq_one_iff h hf₀M.ne_zero).mp h1
          omega
        have hex := exists_monic_irreducible_dvd (monicBound_monic h hf₀M.ne_zero) hφ_nu
        let π := hex.choose
        let v := gcrd f₀ (centralEmbed σ m π)
        let u := rdiv f₀ v
        have hstep := centralDecomp_step h hf₀M hφ hex.choose_spec.1
          hex.choose_spec.2.1 hex.choose_spec.2.2
        have hdeg_le : degX f₀ ≤ degX f := by
          have := skewRing_isDomain σ
          have hXpow : (OreExtension.X : SkewRing σ) ^ ε ≠ 0 :=
            pow_ne_zero ε isMonic_X.ne_zero
          rw [hspec.2.1, degX_mul hf₀M.ne_zero hXpow]
          omega
        algCentralGeneral h u ++ [v] ++ List.replicate ε (OreExtension.X : SkewRing σ)
  else
    []
termination_by degX f
decreasing_by
  exact lt_of_lt_of_le hstep.2.2.2.2.2.1 hdeg_le

/-- Correctness of general Algorithm 4.1 (Proposition 4.2): for every monic `f ∈ L[x; σ]`,
`algCentralGeneral h f` terminates, satisfies `(algCentralGeneral h f).prod = f`, and every
returned factor `g` is either `X` or monic with irreducible monic bound `≠ X`. -/
theorem prop_centralcorrect_general {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {f : SkewRing σ} (hf : IsMonic f) :
    (algCentralGeneral h f).prod = f ∧
    ∀ g ∈ algCentralGeneral h f,
      g = (OreExtension.X : SkewRing σ) ∨
        (IsMonic g ∧ Irreducible (monicBound h g) ∧ monicBound h g ≠ Polynomial.X) := by
  suffices ∀ n : ℕ, ∀ f : SkewRing σ, IsMonic f → degX f ≤ n →
      (algCentralGeneral h f).prod = f ∧
      ∀ g ∈ algCentralGeneral h f,
        g = (OreExtension.X : SkewRing σ) ∨
          (IsMonic g ∧ Irreducible (monicBound h g) ∧ monicBound h g ≠ Polynomial.X) by
    exact this (degX f) f hf le_rfl
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    have hfd0 : degX f = 0 := Nat.eq_zero_of_le_zero hdeg
    rw [algCentralGeneral]
    classical
    simp only [hf, ↓reduceDIte]
    have hspec := (exists_strip_X f hf).choose_spec.choose_spec
    have hf₀_deg : degX (exists_strip_X f hf).choose = 0 := by
      have := skewRing_isDomain σ
      have hXpow : (OreExtension.X : SkewRing σ) ^ (exists_strip_X f hf).choose_spec.choose ≠ 0 :=
        pow_ne_zero _ isMonic_X.ne_zero
      have hmul := degX_mul hspec.1.ne_zero hXpow
      rw [← hspec.2.1, hfd0] at hmul
      omega
    have hf₀1 : (exists_strip_X f hf).choose = 1 :=
      eq_one_of_isMonic_of_degX_eq_zero hspec.1 hf₀_deg
    split_ifs with h1
    · refine ⟨?_, fun g hg => Or.inl (List.eq_of_mem_replicate hg)⟩
      exact (List.prod_replicate _ _).trans
        ((one_mul _).symm.trans ((congrArg (· * _) h1.symm).trans hspec.2.1.symm))
    · exact absurd hf₀1 h1
  | succ n ih =>
    intro f hf hdeg
    rw [algCentralGeneral]
    classical
    simp only [hf, ↓reduceDIte]
    have hspec := (exists_strip_X f hf).choose_spec.choose_spec
    split_ifs with hf₀1 hφ
    · refine ⟨?_, fun g hg => Or.inl (List.eq_of_mem_replicate hg)⟩
      exact (List.prod_replicate _ _).trans
        ((one_mul _).symm.trans ((congrArg (· * _) hf₀1.symm).trans hspec.2.1.symm))
    · have hf₀M : IsMonic (exists_strip_X f hf).choose := hspec.1
      have hnotX : ¬ IsRightDvd (OreExtension.X : SkewRing σ) (exists_strip_X f hf).choose :=
        hspec.2.2.resolve_left hf₀1
      have hnotX_bound : ¬ Polynomial.X ∣ monicBound h (exists_strip_X f hf).choose :=
        not_X_dvd_monicBound_of_not_isRightDvd_X h hf₀M.ne_zero hnotX
      refine ⟨?_, ?_⟩
      · rw [List.prod_append, List.prod_singleton, List.prod_replicate, ← hspec.2.1]
      · intro g hg
        rcases List.mem_append.mp hg with hg1 | hg2
        · rw [List.mem_singleton] at hg1; subst hg1
          exact Or.inr ⟨hf₀M, hφ,
            (not_X_dvd_iff_ne_X_of_monic_irreducible (monicBound_monic h hf₀M.ne_zero) hφ).mp
              hnotX_bound⟩
        · exact Or.inl (List.eq_of_mem_replicate hg2)
    · have hf₀M : IsMonic (exists_strip_X f hf).choose := hspec.1
      have hnotX : ¬ IsRightDvd (OreExtension.X : SkewRing σ) (exists_strip_X f hf).choose :=
        hspec.2.2.resolve_left hf₀1
      have hnotX_bound : ¬ Polynomial.X ∣ monicBound h (exists_strip_X f hf).choose :=
        not_X_dvd_monicBound_of_not_isRightDvd_X h hf₀M.ne_zero hnotX
      have hf₀_pos : 0 < degX (exists_strip_X f hf).choose := by
        by_contra h0; exact hf₀1 (eq_one_of_isMonic_of_degX_eq_zero hf₀M (by omega))
      have hφ_nu : ¬ IsUnit (monicBound h (exists_strip_X f hf).choose) := by
        intro hφu
        have h1 := Polynomial.eq_of_monic_of_associated
          (monicBound_monic h hf₀M.ne_zero) Polynomial.monic_one
          (associated_one_iff_isUnit.mpr hφu)
        have := (monicBound_eq_one_iff h hf₀M.ne_zero).mp h1
        omega
      have hex := exists_monic_irreducible_dvd (monicBound_monic h hf₀M.ne_zero) hφ_nu
      have hstep := centralDecomp_step h hf₀M hφ hex.choose_spec.1
        hex.choose_spec.2.1 hex.choose_spec.2.2
      have hdeg_f₀_le : degX (exists_strip_X f hf).choose ≤ degX f := by
        have := skewRing_isDomain σ
        have hXpow : (OreExtension.X : SkewRing σ) ^ (exists_strip_X f hf).choose_spec.choose ≠ 0 :=
          pow_ne_zero _ isMonic_X.ne_zero
        have hmul := degX_mul hf₀M.ne_zero hXpow
        rw [← hspec.2.1] at hmul
        omega
      have hu_le : degX (rdiv (exists_strip_X f hf).choose
          (gcrd (exists_strip_X f hf).choose (centralEmbed σ m hex.choose))) ≤ n := by
        have := hstep.2.2.2.2.2.1
        omega
      have hrec := ih _ hstep.2.1 hu_le
      refine ⟨?_, ?_⟩
      · rw [List.prod_append, List.prod_append, List.prod_singleton, List.prod_replicate,
          hrec.1, ← hstep.2.2.1, ← hspec.2.1]
      · intro g hg
        rcases List.mem_append.mp hg with hg12 | hg3
        · rcases List.mem_append.mp hg12 with hg1 | hg2
          · exact hrec.2 g hg1
          · rw [List.mem_singleton] at hg2; subst hg2
            have hπ_ne_X : hex.choose ≠ Polynomial.X := by
              intro hEq
              exact hnotX_bound (hEq ▸ hex.choose_spec.2.2)
            exact Or.inr ⟨hstep.1, hstep.2.2.2.2.2.2.symm ▸ hex.choose_spec.2.1,
              hstep.2.2.2.2.2.2.symm ▸ hπ_ne_X⟩
        · exact Or.inl (List.eq_of_mem_replicate hg3)

end

end GeneralCentralDecomp

/-! ### Quantum-Plane Skew Polynomial Ring `K(t)[x; σ]` -/

section QuantumPlaneConstruction

noncomputable section

variable (K : Type*) [Field K]

/-- The central base subfield `K(T) = K(t^m) ⊂ K(t)` of the quantum-plane dilation automorphism. -/
abbrev CentralBase (m : ℕ) : IntermediateField K (RatFunc K) :=
  IntermediateField.adjoin K {(RatFunc.X : RatFunc K) ^ m}

/-- The central variable `T = t^m ∈ K(T)`. -/
def centralVar (m : ℕ) : CentralBase K m :=
  ⟨(RatFunc.X : RatFunc K) ^ m, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

theorem coe_centralVar (m : ℕ) :
    ((centralVar K m : CentralBase K m) : RatFunc K) = (RatFunc.X : RatFunc K) ^ m := by
  rfl

/-- `t^m` is not a constant in `K(t)` when `m > 0`. -/
theorem not_exists_X_pow_eq_C {m : ℕ} (hm : 0 < m) :
    ¬ ∃ c : K, (RatFunc.X : RatFunc K) ^ m = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 : algebraMap K[X] (RatFunc K) (Polynomial.X ^ m) =
      algebraMap K[X] (RatFunc K) (Polynomial.C c) := by
    rw [map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, hc]
  have h2 : (Polynomial.X : K[X]) ^ m = Polynomial.C c :=
    RatFunc.algebraMap_injective K h1
  have h3 := congrArg Polynomial.natDegree h2
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at h3
  omega

/-- `t^m` is transcendental over `K` when `m > 0`. -/
theorem transcendental_X_pow {m : ℕ} (hm : 0 < m) :
    Transcendental K ((RatFunc.X : RatFunc K) ^ m) :=
  RatFunc.transcendental_of_ne_C _ (not_exists_X_pow_eq_C K hm)

/-- `K`-algebra isomorphism `K(T) ≃ₐ[K] CentralBase K m` sending `T ↦ t^m`. -/
def centralBaseEquivRatFunc {m : ℕ} (hm : 0 < m) : RatFunc K ≃ₐ[K] CentralBase K m :=
  RatFunc.algEquivOfTranscendental ((RatFunc.X : RatFunc K) ^ m) (transcendental_X_pow K hm)

theorem centralBaseEquivRatFunc_X {m : ℕ} (hm : 0 < m) :
    ((centralBaseEquivRatFunc K hm RatFunc.X : CentralBase K m) : RatFunc K) =
      (RatFunc.X : RatFunc K) ^ m :=
  RatFunc.algEquivOfTranscendental_X ((RatFunc.X : RatFunc K) ^ m) (transcendental_X_pow K hm)

/-- `K(ω t) = K(t)` when `ω ≠ 0`. -/
private theorem adjoin_C_mul_X_eq_top {ω : K} (hω : ω ≠ 0) :
    IntermediateField.adjoin K {RatFunc.C ω * (RatFunc.X : RatFunc K)} = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X (K := K), IntermediateField.adjoin_le_iff]
  rintro y rfl
  have h1 : RatFunc.C ω * (RatFunc.X : RatFunc K) ∈
      IntermediateField.adjoin K {RatFunc.C ω * (RatFunc.X : RatFunc K)} :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have h2 : RatFunc.C ω⁻¹ ∈
      IntermediateField.adjoin K {RatFunc.C ω * (RatFunc.X : RatFunc K)} := by
    rw [← RatFunc.algebraMap_eq_C]
    exact IntermediateField.algebraMap_mem _ ω⁻¹
  have hmul := mul_mem h2 h1
  have hEq : RatFunc.C ω⁻¹ * (RatFunc.C ω * (RatFunc.X : RatFunc K)) = RatFunc.X := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hω, map_one, one_mul]
  rwa [hEq] at hmul

end

noncomputable section

/-- The `K`-algebra dilation automorphism `σ : K(t) ≃ₐ[K] K(t)` with `σ(t) = ω t`. -/
def dilationAut {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) : RatFunc K ≃ₐ[K] RatFunc K :=
  RatFunc.algEquivOfAdjoinEqTop (adjoin_C_mul_X_eq_top K (hω.ne_zero (Nat.ne_of_gt hm)))

theorem dilationAut_X {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    dilationAut hω hm RatFunc.X = RatFunc.C ω * RatFunc.X := by
  unfold dilationAut
  exact RatFunc.algEquivOfAdjoinEqTop_X _

theorem dilationAut_pow_X {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (k : ℕ) :
    (dilationAut hω hm ^ k) RatFunc.X = RatFunc.C (ω ^ k) * RatFunc.X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, dilationAut_X]
    have hC : dilationAut hω hm (RatFunc.C (ω ^ k)) = RatFunc.C (ω ^ k) := by
      rw [← RatFunc.algebraMap_eq_C]
      exact (dilationAut hω hm).commutes (ω ^ k)
    rw [hC, ← mul_assoc, ← map_mul, mul_comm (ω ^ k) ω, pow_succ']

theorem dilationAut_pow_m {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    dilationAut hω hm ^ m = 1 := by
  apply RatFunc.algEquiv_ext
  rw [dilationAut_pow_X, hω.pow_eq_one, map_one, one_mul, AlgEquiv.one_apply]

theorem dilationAut_pow_ne_one {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    dilationAut hω hm ^ k ≠ 1 := by
  intro heq
  have h1 := congrArg (fun e : RatFunc K ≃ₐ[K] RatFunc K => e RatFunc.X) heq
  rw [dilationAut_pow_X, AlgEquiv.one_apply] at h1
  have h2 : RatFunc.C (ω ^ k) = 1 := mul_right_cancel₀ RatFunc.X_ne_zero (by simpa using h1)
  have h3 : ω ^ k = 1 := RatFunc.C_injective (by simpa using h2)
  have hdvd : m ∣ k := hω.dvd_of_pow_eq_one k h3
  have hle := Nat.le_of_dvd hk0 hdvd
  omega

theorem dilationAut_mem_centralBase {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {x : RatFunc K} (hx : x ∈ CentralBase K m) :
    dilationAut hω hm x = x := by
  have hgen : dilationAut hω hm ((RatFunc.X : RatFunc K) ^ m) = (RatFunc.X : RatFunc K) ^ m := by
    rw [map_pow, dilationAut_X, mul_pow, ← map_pow, hω.pow_eq_one, map_one, one_mul]
  let E : IntermediateField K (RatFunc K) :=
    { carrier := { y | dilationAut hω hm y = y }
      mul_mem' := fun {a b} ha hb => by change _ = _; rw [map_mul, ha, hb]
      one_mem' := map_one _
      add_mem' := fun {a b} ha hb => by change _ = _; rw [map_add, ha, hb]
      zero_mem' := map_zero _
      algebraMap_mem' := fun c => (dilationAut hω hm).commutes c
      inv_mem' := fun {a} ha => by change _ = _; rw [map_inv₀, ha] }
  have hle : CentralBase K m ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y rfl
    exact hgen
  exact hle hx

/-- The dilation automorphism viewed as a `K(T)`-algebra automorphism `K(t) ≃ₐ[K(T)] K(t)`. -/
def dilationAutOverBase {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    RatFunc K ≃ₐ[CentralBase K m] RatFunc K where
  toRingEquiv := (dilationAut hω hm).toRingEquiv
  commutes' := fun ⟨_, hx⟩ => dilationAut_mem_centralBase hω hm hx

theorem dilationAutOverBase_apply {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (x : RatFunc K) :
    dilationAutOverBase hω hm x = dilationAut hω hm x := by
  rfl

theorem dilationAutOverBase_pow_apply {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (k : ℕ) (x : RatFunc K) :
    (dilationAutOverBase hω hm ^ k) x = (dilationAut hω hm ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]
    rfl

theorem finiteDimensional_ratFunc_over_centralBase (K : Type*) [Field K] {m : ℕ} (hm : 0 < m) :
    FiniteDimensional (CentralBase K m) (RatFunc K) := by
  have hfin : Module.finrank (CentralBase K m) (RatFunc K) = m :=
    TauCeti.RatFunc.finrank_adjoin_X_pow K m
  exact Module.finite_of_finrank_pos (by omega)

/-- The quantum-plane dilation automorphism satisfies `IsCyclicFixed (CentralBase K m) σ m`:
exact order `m`, fixed field `K(t^m)`, and `[K(t) : K(t^m)] = m`. -/
theorem isCyclicFixed_dilationAut {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    IsCyclicFixed (CentralBase K m) (dilationAutOverBase hω hm) m := by
  have hfin : FiniteDimensional (CentralBase K m) (RatFunc K) :=
    finiteDimensional_ratFunc_over_centralBase K hm
  have hfinrank : Module.finrank (CentralBase K m) (RatFunc K) = m :=
    TauCeti.RatFunc.finrank_adjoin_X_pow K m
  have hpowm : dilationAutOverBase hω hm ^ m = 1 := by
    ext x
    rw [dilationAutOverBase_pow_apply, dilationAut_pow_m, AlgEquiv.one_apply, AlgEquiv.one_apply]
  have horder : orderOf (dilationAutOverBase hω hm) = m := by
    rw [orderOf_eq_iff hm]
    refine ⟨hpowm, fun k hkm hk0 heq => dilationAut_pow_ne_one hω hm hk0 hkm ?_⟩
    apply AlgEquiv.ext; intro x
    have := congrArg (fun e : RatFunc K ≃ₐ[CentralBase K m] RatFunc K => e x) heq
    rwa [dilationAutOverBase_pow_apply, AlgEquiv.one_apply] at this
  refine ⟨hm, hpowm, ?_, hfinrank⟩
  intro a
  constructor
  · intro ha
    let H : Subgroup (RatFunc K ≃ₐ[CentralBase K m] RatFunc K) :=
      Subgroup.zpowers (dilationAutOverBase hω hm)
    have hcardH : Nat.card H = m := by
      rw [Nat.card_zpowers, horder]
    have hdim_top : Module.finrank (IntermediateField.fixedField H) (RatFunc K) = m := by
      rw [IntermediateField.finrank_fixedField_eq_card, hcardH]
    have hmul := Module.finrank_mul_finrank (CentralBase K m)
      (IntermediateField.fixedField H) (RatFunc K)
    rw [hdim_top, hfinrank] at hmul
    have hdim1 : Module.finrank (CentralBase K m) (IntermediateField.fixedField H) = 1 := by
      have : Module.finrank (CentralBase K m) (IntermediateField.fixedField H) * m = 1 * m := by
        simpa using hmul
      exact Nat.eq_of_mul_eq_mul_right hm this
    have hbot : IntermediateField.fixedField H = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp hdim1
    have ha_mem : a ∈ IntermediateField.fixedField H := by
      rw [IntermediateField.mem_fixedField_iff]
      rintro g ⟨k, rfl⟩
      dsimp only
      cases k with
      | ofNat n =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast]
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, ha]
      | negSucc n =>
        have hinv : (dilationAutOverBase hω hm)⁻¹ a = a := by
          apply (dilationAutOverBase hω hm).injective
          change (dilationAutOverBase hω hm * (dilationAutOverBase hω hm)⁻¹) a = _
          rw [mul_inv_cancel, AlgEquiv.one_apply, ha]
        rw [zpow_negSucc, ← inv_pow]
        induction (n + 1) with
        | zero => rfl
        | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
    rw [hbot, IntermediateField.mem_bot] at ha_mem
    exact ha_mem
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact dilationAut_mem_centralBase hω hm hx

/-- The quantum-plane skew polynomial ring `R = K(t)[x; σ]` over any field `K` with a primitive
`m`-th root of unity `ω`. -/
abbrev QuantumPlaneRing (K : Type*) [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) : Type _ :=
  SkewRing (dilationAutOverBase hω hm)

/-- The central polynomial ring `C = K(T)[χ]` (`T = t^m`, `χ = x^m`). -/
abbrev QuantumPlaneCenter (K : Type*) [Field K] (m : ℕ) : Type _ :=
  (CentralBase K m)[X]

/-- Canonical embedding of the center `C = K(T)[χ]` into `R = K(t)[x; σ]` sending `χ ↦ x^m`. -/
abbrev qpCentralEmbed {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    QuantumPlaneCenter K m →ₐ[CentralBase K m] QuantumPlaneRing K hω hm :=
  centralEmbed (dilationAutOverBase hω hm) m

theorem qpCentralEmbed_X {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) :
    qpCentralEmbed hω hm Polynomial.X =
      (OreExtension.X : QuantumPlaneRing K hω hm) ^ m :=
  centralEmbed_X (dilationAutOverBase hω hm) m

theorem qpCentralEmbed_C {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (c : CentralBase K m) :
    qpCentralEmbed hω hm (Polynomial.C c) = OreExtension.C (c : RatFunc K) :=
  centralEmbed_C (dilationAutOverBase hω hm) m c

theorem degX_qpCentralEmbed {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (p : QuantumPlaneCenter K m) :
    degX (qpCentralEmbed hω hm p) = m * p.natDegree :=
  degX_centralEmbed hm p

theorem coeff_qpCentralEmbed {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (p : QuantumPlaneCenter K m) (n : ℕ) :
    (qpCentralEmbed hω hm p).coeff n =
      if m ∣ n then (p.coeff (n / m) : RatFunc K) else 0 :=
  coeff_centralEmbed (dilationAutOverBase hω hm) hm p n

/-- Exact center characterization of the quantum plane: `Z(K(t)[x; σ]) = K(T)[χ]`. -/
theorem qp_mem_center_iff {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (r : QuantumPlaneRing K hω hm) :
    r ∈ Subring.center (QuantumPlaneRing K hω hm) ↔
      r ∈ Set.range (qpCentralEmbed hω hm) :=
  mem_center_iff (isCyclicFixed_dilationAut hω hm) r

/-! ### Cyclotomic quantum plane `ℚ(ω)(t)[x; σ]` (Section 1) -/

/-- The `m`-th cyclotomic field `K = ℚ(ω)`. -/
abbrev CyclotomicBase (m : ℕ) : Type := CyclotomicField m ℚ

/-- A chosen primitive `m`-th root of unity `ω ∈ ℚ(ω)`. -/
def cyclotomicOmega (m : ℕ) [NeZero m] : CyclotomicBase m :=
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)

theorem cyclotomicOmega_spec (m : ℕ) [NeZero m] :
    IsPrimitiveRoot (cyclotomicOmega m) m := by
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne m)⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  exact IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)

/-- The paper's primary skew polynomial ring `R = ℚ(ω)(t)[x; σ]`. -/
abbrev QPRing (m : ℕ) [NeZero m] : Type :=
  QuantumPlaneRing (CyclotomicBase m) (cyclotomicOmega_spec m) (Nat.pos_of_ne_zero (NeZero.ne m))

/-- The paper's central polynomial ring `C = ℚ(ω)(T)[χ]`. -/
abbrev QPCenter (m : ℕ) : Type :=
  QuantumPlaneCenter (CyclotomicBase m) m

/-! ### Input normalization via integral representatives (Section 1) -/

/-- A skew polynomial in `K(t)[x; σ]` is integral (`∈ K[t][x; σ]`) if every coefficient lies in
the polynomial subring `K[t] ⊂ K(t)`. -/
def IsIntegralSkewPoly {K : Type*} [Field K] {ω : K} {m : ℕ}
    {hω : IsPrimitiveRoot ω m} {hm : 0 < m} (F : QuantumPlaneRing K hω hm) : Prop :=
  ∀ i : ℕ, F.coeff i ∈ Set.range (algebraMap K[X] (RatFunc K))

/-- Every nonzero `F_in ∈ K(t)[x; σ]` admits a denominator-clearing unit `γ ∈ K(t)ˣ`, an integral
representative `F = C γ * F_in ∈ K[t][x; σ]`, and monic left associate `f = (lc_x F)⁻¹ * F` with
`λ = γ⁻¹ * lc_x F ≠ 0`, `F_in = C λ * f`, sharing the exact same right divisors and irreducibility
as `F_in`. -/
theorem exists_integral_normalization {K : Type*} [Field K] {ω : K} {m : ℕ}
    {hω : IsPrimitiveRoot ω m} {hm : 0 < m} {F_in : QuantumPlaneRing K hω hm} (hF : F_in ≠ 0) :
    ∃ (γ : (RatFunc K)ˣ) (F f : QuantumPlaneRing K hω hm) (lam : RatFunc K),
      IsIntegralSkewPoly F ∧
      F = OreExtension.C (γ : RatFunc K) * F_in ∧
      IsMonic f ∧
      f = monicAssociate F ∧
      lam = (γ⁻¹ : (RatFunc K)ˣ) * lcX F ∧
      lam ≠ 0 ∧
      F_in = OreExtension.C lam * f ∧
      (∀ d : QuantumPlaneRing K hω hm, IsRightDvd d F_in ↔ IsRightDvd d f) ∧
      (Irreducible F_in ↔ Irreducible f) := by
  let D : K[X] := ∏ i ∈ Finset.range (degX F_in + 1), (F_in.coeff i).denom
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (F_in.coeff i)
  have hD_rf_ne : algebraMap K[X] (RatFunc K) D ≠ 0 :=
    (map_ne_zero_iff (algebraMap K[X] (RatFunc K)) (RatFunc.algebraMap_injective K)).mpr hD_ne
  let γ : (RatFunc K)ˣ := Units.mk0 (algebraMap K[X] (RatFunc K) D) hD_rf_ne
  let F : QuantumPlaneRing K hω hm := OreExtension.C (γ : RatFunc K) * F_in
  have hF_int : IsIntegralSkewPoly F := by
    intro i
    rw [OreExtension.coeff_C_mul]
    by_cases hi : i < degX F_in + 1
    · set c := F_in.coeff i
      have hdvd : c.denom ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q * c.num, ?_⟩
      change algebraMap K[X] (RatFunc K) (q * c.num) = algebraMap K[X] (RatFunc K) D * c
      have hden_ne : algebraMap K[X] (RatFunc K) c.denom ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (RatFunc.denom_ne_zero c)
      have hmul_c : algebraMap K[X] (RatFunc K) c.denom * c =
          algebraMap K[X] (RatFunc K) c.num := by
        have hnd := RatFunc.num_div_denom c
        calc algebraMap K[X] (RatFunc K) c.denom * c
            = algebraMap K[X] (RatFunc K) c.denom *
                (algebraMap K[X] (RatFunc K) c.num / algebraMap K[X] (RatFunc K) c.denom) := by
              rw [hnd]
          _ = algebraMap K[X] (RatFunc K) c.num := mul_div_cancel₀ _ hden_ne
      rw [hq, map_mul, map_mul]
      calc algebraMap K[X] (RatFunc K) q * algebraMap K[X] (RatFunc K) c.num
          = algebraMap K[X] (RatFunc K) q * (algebraMap K[X] (RatFunc K) c.denom * c) := by
            rw [hmul_c]
        _ = algebraMap K[X] (RatFunc K) c.denom * algebraMap K[X] (RatFunc K) q * c := by ring
    · have h0 : F_in.coeff i = 0 := coeff_eq_zero_of_degX_lt (by omega)
      rw [h0, mul_zero]
      exact ⟨0, map_zero _⟩
  have hF0 : F ≠ 0 := by
    intro hz
    have hmul := congrArg (fun p => OreExtension.C ((γ⁻¹ : (RatFunc K)ˣ) : RatFunc K) * p) hz
    simp only [F, ← mul_assoc, ← OreExtension.C_mul, Units.inv_mul, OreExtension.C_one,
      one_mul, mul_zero] at hmul
    exact hF hmul
  let f : QuantumPlaneRing K hω hm := monicAssociate F
  have hfM : IsMonic f := isMonic_monicAssociate hF0
  let lam : RatFunc K := ((γ⁻¹ : (RatFunc K)ˣ) : RatFunc K) * lcX F
  have hlam0 : lam ≠ 0 := mul_ne_zero (Units.ne_zero _) (lcX_eq_zero.not.mpr hF0)
  have hF_in_eq : F_in = OreExtension.C lam * f := by
    calc F_in = OreExtension.C ((γ⁻¹ : (RatFunc K)ˣ) : RatFunc K) * F := by
          simp only [F, ← mul_assoc, ← OreExtension.C_mul, Units.inv_mul, OreExtension.C_one,
            one_mul]
      _ = OreExtension.C ((γ⁻¹ : (RatFunc K)ˣ) : RatFunc K) *
            (OreExtension.C (lcX F) * f) := by
          rw [monicAssociate_mul_lcX F hF0]
      _ = OreExtension.C lam * f := by
          rw [← mul_assoc, ← OreExtension.C_mul]
  have hC_unit : IsUnit (OreExtension.C lam : QuantumPlaneRing K hω hm) :=
    isUnit_iff_degX_eq_zero.mpr ⟨by
      intro hz
      have h0 : lam = 0 := by
        have := congrArg (fun p : QuantumPlaneRing K hω hm => p.coeff 0) hz
        simpa [OreExtension.coeff_C] using this
      exact hlam0 h0, degX_C lam⟩
  have hdvd_iff : ∀ d : QuantumPlaneRing K hω hm, IsRightDvd d F_in ↔ IsRightDvd d f := by
    intro d
    rcases hC_unit with ⟨u, hu⟩
    constructor
    · intro hd
      rcases isRightDvd_iff.mp hd with ⟨q, hq⟩
      refine isRightDvd_iff.mpr ⟨(↑u⁻¹ : QuantumPlaneRing K hω hm) * q, ?_⟩
      calc f = 1 * f := (one_mul _).symm
        _ = ((↑u⁻¹ : QuantumPlaneRing K hω hm) * (u : QuantumPlaneRing K hω hm)) * f := by
            rw [Units.inv_mul]
        _ = (↑u⁻¹ : QuantumPlaneRing K hω hm) * F_in := by rw [mul_assoc, hu, ← hF_in_eq]
        _ = ((↑u⁻¹ : QuantumPlaneRing K hω hm) * q) * d := by rw [hq, mul_assoc]
    · intro hd
      rcases isRightDvd_iff.mp hd with ⟨q, hq⟩
      exact isRightDvd_iff.mpr ⟨OreExtension.C lam * q, by rw [hF_in_eq, hq, mul_assoc]⟩
  have hirr_iff : Irreducible F_in ↔ Irreducible f := by
    rcases hC_unit with ⟨u, hu⟩
    have hdeg_eq : degX F_in = degX f := by
      rw [hF_in_eq, degX_mul (hu ▸ u.ne_zero) hfM.ne_zero, degX_C, zero_add]
    rw [irreducible_iff_no_proper_rightDvd, irreducible_iff_no_proper_rightDvd, hdeg_eq]
    constructor
    · rintro ⟨hpos, hall⟩; exact ⟨hpos, fun d hd => hall d ((hdvd_iff d).mpr hd)⟩
    · rintro ⟨hpos, hall⟩; exact ⟨hpos, fun d hd => hall d ((hdvd_iff d).mp hd)⟩
  exact ⟨γ, F, f, lam, hF_int, rfl, hfM, rfl, rfl, hlam0, hF_in_eq, hdvd_iff, hirr_iff⟩

/-- Concrete normalization helper returning `(λ, f)` with `F_in = C λ * f` and `f` monic. -/
def normalizeInput {K : Type*} [Field K] {ω : K} {m : ℕ}
    {hω : IsPrimitiveRoot ω m} {hm : 0 < m} (F_in : QuantumPlaneRing K hω hm) :
    RatFunc K × QuantumPlaneRing K hω hm :=
  (lcX F_in, monicAssociate F_in)

theorem normalizeInput_spec {K : Type*} [Field K] {ω : K} {m : ℕ}
    {hω : IsPrimitiveRoot ω m} {hm : 0 < m} {F_in : QuantumPlaneRing K hω hm} (hF : F_in ≠ 0) :
    (normalizeInput F_in).1 ≠ 0 ∧ IsMonic (normalizeInput F_in).2 ∧
      F_in = OreExtension.C (normalizeInput F_in).1 * (normalizeInput F_in).2 :=
  ⟨lcX_eq_zero.not.mpr hF, isMonic_monicAssociate hF, (monicAssociate_mul_lcX F_in hF).symm⟩

/-! ### Main Theorems of Sections 3 and 4 -/

universe u

/-- **Fact 3.1** (`fact:degrees`, `main.tex:353–369`): for any nonzero `f ∈ K(t)[x; σ]` whose monic
bound is an irreducible central polynomial `π ∈ K(T)[χ]` with `π ≠ χ`, the quotient
`A = R / R π` is a central simple `F_π`-algebra of degree `m` (`F_π = C / (π)`), `A ≃ₐ M_r(D)`
with `d = ind(A)`, `r d = m`, every irreducible factor of `f` has `x`-degree `s d`, every complete
factorization of `f` has length `ℓ = deg_x(f) / (s d)`, and `End_A(R / R f) ≃ₐ M_ℓ(Dᵐᵒᵖ)`. -/
theorem fact_degrees {K : Type u} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {f : QuantumPlaneRing K hω hm} {π : QuantumPlaneCenter K m}
    (hf : f ≠ 0) (hπ_eq : monicBound (isCyclicFixed_dilationAut hω hm) f = π)
    (hπ : Irreducible π) (hπ_ne_X : π ≠ Polynomial.X) :
    have h : IsCyclicFixed (CentralBase K m) (dilationAutOverBase hω hm) m :=
      isCyclicFixed_dilationAut hω hm
    have hX : ¬ Polynomial.X ∣ π :=
      (not_X_dvd_iff_ne_X_of_monic_irreducible
        (hπ_eq ▸ monicBound_monic h hf) hπ).mpr hπ_ne_X
    have : Fact (Irreducible π) := ⟨hπ⟩
    let s := π.natDegree
    let d := cyclicIndex h hπ hX
    let r := m / d
    have hdvd : IsRightDvd f (qpCentralEmbed hω hm π) := hπ_eq ▸ monicBound_isRightDvd h f
    0 < s ∧ 0 < d ∧ r * d = m ∧ (s * d) ∣ degX f ∧
    (∀ a p b : QuantumPlaneRing K hω hm, f = a * p * b → Irreducible p → degX p = s * d) ∧
    (∀ (c : RatFunc K) (hs : List (QuantumPlaneRing K hω hm)),
      c ≠ 0 → (∀ p ∈ hs, Irreducible p) → f = OreExtension.C c * hs.prod →
      hs.length * (s * d) = degX f) ∧
    (∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra (AdjoinRoot π) D)
        (_ : Algebra.IsCentral (AdjoinRoot π) D) (_ : FiniteDimensional (AdjoinRoot π) D),
        TauCeti.Algebra.deg (AdjoinRoot π) D = d ∧
        Nonempty (CyclicQuot h π ≃ₐ[AdjoinRoot π] Matrix (Fin r) (Fin r) D) ∧
        Nonempty (CyclicEigenring h π f hdvd ≃ₐ[AdjoinRoot π]
          Matrix (Fin (degX f / (s * d))) (Fin (degX f / (s * d))) Dᵐᵒᵖ)) ∧
    (Irreducible f ↔ degX f = s * d) ∧
    (Irreducible f ↔ ∀ φ : CyclicEigenring h π f hdvd, φ ≠ 0 → IsUnit φ) := by
  have h : IsCyclicFixed (CentralBase K m) (dilationAutOverBase hω hm) m :=
    isCyclicFixed_dilationAut hω hm
  have hX : ¬ Polynomial.X ∣ π :=
    (not_X_dvd_iff_ne_X_of_monic_irreducible
      (hπ_eq ▸ monicBound_monic h hf) hπ).mpr hπ_ne_X
  exact fact_degrees_general h hf hπ_eq hπ hX

/-- **Corollary 3.2** (`cor:maxdeg`, `main.tex:377–382`): if `f ∈ K(t)[x; σ]` is monic with
irreducible monic bound `π ≠ χ` and `deg_x(π) = m * deg_x(f)`, then `f` is irreducible. -/
theorem cor_maxdeg {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {f : QuantumPlaneRing K hω hm} {π : QuantumPlaneCenter K m}
    (hf : IsMonic f) (hπ_eq : monicBound (isCyclicFixed_dilationAut hω hm) f = π)
    (hπ : Irreducible π) (hπ_ne_X : π ≠ Polynomial.X)
    (hdeg : degX (qpCentralEmbed hω hm π) = m * degX f) :
    Irreducible f := by
  let h := isCyclicFixed_dilationAut hω hm
  have hX : ¬ Polynomial.X ∣ π :=
    (not_X_dvd_iff_ne_X_of_monic_irreducible
      (hπ_eq ▸ monicBound_monic h hf.ne_zero) hπ).mpr hπ_ne_X
  exact cor_maxdeg_general h hf hπ_eq hπ hX hdeg

/-- **Algorithm 4.1** (`alg:central`, `main.tex:392–425`): central decomposition stage in the
quantum plane `K(t)[x; σ]`. -/
def algCentral {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (f : QuantumPlaneRing K hω hm) :
    List (QuantumPlaneRing K hω hm) :=
  algCentralGeneral (isCyclicFixed_dilationAut hω hm) f

/-- **Proposition 4.2** (`prop:centralcorrect`, `main.tex:434–439`): Algorithm 4.1 terminates,
preserves the product `(algCentral hω hm f).prod = f`, and apart from returned copies of `x`,
each factor is monic with irreducible monic bound different from `χ = x^m`. -/
theorem prop_centralcorrect {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {f : QuantumPlaneRing K hω hm} (hf : IsMonic f) :
    (algCentral hω hm f).prod = f ∧
    ∀ g ∈ algCentral hω hm f,
      g = (OreExtension.X : QuantumPlaneRing K hω hm) ∨
        (IsMonic g ∧ Irreducible (monicBound (isCyclicFixed_dilationAut hω hm) g) ∧
          monicBound (isCyclicFixed_dilationAut hω hm) g ≠ Polynomial.X) :=
  prop_centralcorrect_general (isCyclicFixed_dilationAut hω hm) hf

/-- Reduced norm `Norm(g) ∈ C = K(T)[χ]` of a quantum-plane skew polynomial `g ∈ K(t)[x; σ]`
(Section 4.1, `main.tex:490–515`). -/
abbrev qpReducedNorm {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (g : QuantumPlaneRing K hω hm) :
    QuantumPlaneCenter K m :=
  reducedNorm (isCyclicFixed_dilationAut hω hm) g

/-- Multiplicativity of the quantum-plane reduced norm. -/
theorem qpReducedNorm_mul {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (g₁ g₂ : QuantumPlaneRing K hω hm) :
    qpReducedNorm hω hm (g₁ * g₂) = qpReducedNorm hω hm g₁ * qpReducedNorm hω hm g₂ :=
  reducedNorm_mul (isCyclicFixed_dilationAut hω hm) g₁ g₂

/-- The reduced norm is a central left multiple of `g`, so the monic bound of `g` divides the
monic associate of `Norm(g)` in `C`. -/
theorem monicBound_dvd_commMonicAssociate_qpReducedNorm {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {g : QuantumPlaneRing K hω hm} (hg : g ≠ 0) :
    monicBound (isCyclicFixed_dilationAut hω hm) g ∣
      commMonicAssociate (qpReducedNorm hω hm g) :=
  (monicBound_dvd_reducedNorm (isCyclicFixed_dilationAut hω hm) hg).trans
    (associated_commMonicAssociate (reducedNorm_ne_zero _ hg)).dvd

/-- **Proposition 4.3** (`prop:normprefilter`, `main.tex:520–524`): if `g ∈ K(t)[x; σ]` is monic
and the monic associate of `Norm(g)` is irreducible in `C = K(T)[χ]`, then `g` is irreducible
in `K(t)[x; σ]`. -/
theorem prop_normprefilter {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g : QuantumPlaneRing K hω hm} (hg : IsMonic g)
    (hirr : Irreducible (commMonicAssociate (qpReducedNorm hω hm g))) :
    Irreducible g :=
  irreducible_of_irreducible_monicAssociate_reducedNorm (isCyclicFixed_dilationAut hω hm) hg hirr

end

end QuantumPlaneConstruction

end Papers.arxiv_2607_02751
