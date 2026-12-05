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

public import Papers.arxiv_2607_02751.PrimeReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Level Modular Factorization Algorithms (Sections 6.2, 7, and 8)

This module formalizes the bounded modular search, interpolation, lifting, and full two-level
factorization algorithms of `arXiv:2607.02751`:
- Search budgets `OneSpecBudget`, `LiftBudget`, `GlobalBudget` (`main.tex:778, 883, 963`),
- **Algorithm 6.3** (`algOneSpecialization`) and its soundness (`algOneSpecialization_sound`),
- Basis coordinates in `L_a = K(θ_a)` and **Definition 7.1** (`IsBCompatible`),
- **Algorithm 7.2** (`algLift`) and its soundness (`algLift_sound`),
- **Algorithm 8.1** (`algFull`) and **Theorem 8.2** (`thm_algFull_correct`).
-/

public section

namespace Papers.arxiv_2607_02751

open TauCeti
open scoped Polynomial NumberField

section ModularAlgorithms

noncomputable section

/-! ### Finite Search Budgets -/

/-- Finite inert-prime and modular block-recombination budget `B_a = (M_a, Q_a, C_a)` for
Algorithm 6.3 (`main.tex:778–783`). -/
@[ext]
structure OneSpecBudget where
  /-- Maximum number of good inert primes used for specialization `a`. -/
  M_a : ℕ
  /-- Upper bound on the ideal norm `N_{K/ℚ}(q)` of primes tested. -/
  Q_a : ℕ
  /-- Maximum number of candidate block collections passed to CRT and reconstruction. -/
  C_a : ℕ

/-- Finite lifting budget `B_lift = (r_max, B, C_loc, C_tup)` for Algorithm 7.2
(`main.tex:883–887`). -/
@[ext]
structure LiftBudget where
  /-- Maximum number of characteristic-zero specializations used. -/
  r_max : ℕ
  /-- Degree bound on numerator and denominator polynomials in `T`. -/
  B : ℕ
  /-- Maximum number of local degree-`e` right divisors retained per specialization. -/
  C_loc : ℕ
  /-- Maximum number of `B`-compatible tuples tested for rational reconstruction. -/
  C_tup : ℕ

/-- Global search budget `B = (B_spec, {B_a}, B_lift)` for Algorithm 8.1 (`main.tex:963–968`). -/
@[ext]
structure GlobalBudget (K : Type*) [Field K] [NumberField K] where
  /-- Finite range `B_spec` of central specializations `a ∈ 𝓞 K` to test. -/
  specRange : List (𝓞 K)
  /-- Per-specialization budget `B_a` passed to Algorithm 6.3. -/
  specBudgets : 𝓞 K → OneSpecBudget
  /-- Lifting budget `B_lift` passed to Algorithm 7.2. -/
  liftBudget : LiftBudget

/-! ### Irreducibility Certification Helper -/

/-- If `f ∈ L[x; σ]` has positive degree `d` and every irreducible factor of `f` has degree `d`,
then `f` itself is irreducible. -/
theorem irreducible_of_degX_eq_of_forall_irred_degX {F L : Type*} [Field F] [Field L]
    [Algebra F L] {σ : L ≃ₐ[F] L} {f : SkewRing σ} {d : ℕ} (hd : 0 < d)
    (hdeg : degX f = d)
    (hall : ∀ p₁ r p₂ : SkewRing σ, f = p₁ * r * p₂ → Irreducible r → degX r = d) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by
    intro h0; rw [h0, degX_zero] at hdeg; omega
  rw [irreducible_iff_no_proper_rightDvd]
  refine ⟨by omega, fun g hg => ?_⟩
  rcases isRightDvd_iff.mp hg with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro h0; rw [h0, zero_mul] at hq; exact hf0 hq
  have hg0 : g ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hf0 hq
  have hdeg_sum : degX f = degX q + degX g := by rw [hq, degX_mul hq0 hg0]
  by_cases hg_zero : degX g = 0
  · exact Or.inl hg_zero
  · have hg_pos : 0 < degX g := Nat.pos_of_ne_zero hg_zero
    obtain ⟨hs, hprod, hM_irr⟩ :=
      exists_monic_irreducible_factorization (monicAssociate g) (isMonic_monicAssociate hg0)
    have hne : hs ≠ [] := by
      intro hnil
      rw [hnil, List.prod_nil] at hprod
      have hdg : degX g = 0 := by
        rw [← degX_monicAssociate hg0, hprod, degX_one]
      omega
    cases hs with
    | nil => exact absurd rfl hne
    | cons r t =>
      rw [List.prod_cons] at hprod
      have hr_irr : Irreducible r := (hM_irr r List.mem_cons_self).2
      have hr_deg : degX r = d := by
        refine hall (q * OreExtension.C (lcX g)) r t.prod ?_ hr_irr
        calc f = q * g := hq
          _ = q * (OreExtension.C (lcX g) * monicAssociate g) := by
              rw [monicAssociate_mul_lcX g hg0]
          _ = q * (OreExtension.C (lcX g) * (r * t.prod)) := by rw [hprod]
          _ = q * OreExtension.C (lcX g) * r * t.prod := by simp [mul_assoc]
      have hrt0 : t.prod ≠ 0 :=
        (isMonic_list_prod fun p hp => (hM_irr p (List.mem_cons_of_mem r hp)).1).ne_zero
      have hdeg_g : degX g = degX r + degX t.prod := by
        rw [← degX_monicAssociate hg0, hprod, degX_mul hr_irr.ne_zero hrt0]
      exact Or.inr (by omega)

/-- If `f = q * h` is a product of monic skew polynomials, then `q` is monic. -/
theorem isMonic_left_of_mul {F L : Type*} [Field F] [Field L] [Algebra F L] {σ : L ≃ₐ[F] L}
    {q h : SkewRing σ} (hqh : IsMonic (q * h)) (hh : IsMonic h) : IsMonic q := by
  have h1 := hqh.lcX_eq_one
  rw [lcX_mul, hh.lcX_eq_one, map_one, mul_one] at h1
  exact isMonic_iff.mpr h1

/-! ### Algorithm 6.3: Factoring One Specialization -/

/-- Recursive certification loop of Algorithm 6.3 (`main.tex:788–831`): repeatedly selects a
candidate monic right divisor `h_hat` of degree `blockDeg` from the budget-capped proposer
(up to `budget.C_a` candidates), certifies it by exact right division `rrem cur h_hat = 0`,
and recurses on the cofactor `rdiv cur h_hat`. -/
def algOneSpecLoop {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (a : K)
    [Fact (Irreducible (kummerPoly K m a))]
    (blockDeg : ℕ) (hblock : 0 < blockDeg) (budget : OneSpecBudget)
    (propose : SpecSkewRing hω hm a → OneSpecBudget → List (SpecSkewRing hω hm a))
    (cur : SpecSkewRing hω hm a) : Option (List (SpecSkewRing hω hm a)) := by
  classical
  if h1 : cur = 1 then
    exact some []
  else if hEq : degX cur = blockDeg then
    exact some [cur]
  else if hLt : blockDeg < degX cur then
    let cands := (propose cur budget).take budget.C_a
    match hfind : cands.find? fun h =>
        decide (IsMonic h ∧ degX h = blockDeg ∧ rrem cur h = 0) with
    | none => exact none
    | some h =>
      let q := rdiv cur h
      have hterm : degX q < degX cur := by
        have hmem := List.find?_some hfind
        rw [decide_eq_true_eq] at hmem
        have hcur_eq : cur = q * h := by
          have hdiv := rdiv_mul_add_rrem cur h
          rwa [hmem.2.2, add_zero] at hdiv
        have hcur0 : cur ≠ 0 := by intro hz; rw [hz, degX_zero] at hLt; omega
        have hq0 : q ≠ 0 := by intro hz; rw [hz, zero_mul] at hcur_eq; exact hcur0 hcur_eq
        have hdeg_eq : degX cur = degX q + degX h := by
          rw [hcur_eq, degX_mul hq0 hmem.1.ne_zero]
        omega
      exact (algOneSpecLoop hω hm a blockDeg hblock budget propose q).map fun qs => qs ++ [h]
  else
    exact none
termination_by degX cur

/-- Soundness invariant of `algOneSpecLoop`: any returned list multiplies to `cur` and consists
solely of monic irreducible factors of exact degree `blockDeg`. -/
theorem algOneSpecLoop_sound {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (a : K)
    [Fact (Irreducible (kummerPoly K m a))]
    (blockDeg : ℕ) (hblock : 0 < blockDeg) (budget : OneSpecBudget)
    (propose : SpecSkewRing hω hm a → OneSpecBudget → List (SpecSkewRing hω hm a))
    (cur : SpecSkewRing hω hm a) (hs : List (SpecSkewRing hω hm a))
    (hcurM : IsMonic cur)
    (hall : ∀ p₁ r p₂ : SpecSkewRing hω hm a,
      cur = p₁ * r * p₂ → Irreducible r → degX r = blockDeg)
    (hres : algOneSpecLoop hω hm a blockDeg hblock budget propose cur = some hs) :
    hs.prod = cur ∧ ∀ h ∈ hs, IsMonic h ∧ degX h = blockDeg ∧ Irreducible h := by
  classical
  suffices ∀ n : ℕ, ∀ cur hs, degX cur ≤ n → IsMonic cur →
      (∀ p₁ r p₂ : SpecSkewRing hω hm a,
        cur = p₁ * r * p₂ → Irreducible r → degX r = blockDeg) →
      algOneSpecLoop hω hm a blockDeg hblock budget propose cur = some hs →
      hs.prod = cur ∧ ∀ h ∈ hs, IsMonic h ∧ degX h = blockDeg ∧ Irreducible h from
    this (degX cur) cur hs le_rfl hcurM hall hres
  intro n
  induction n with
  | zero =>
    intro cur hs hle hcurM _ hres
    have hcur1 : cur = 1 := by
      have hC := eq_C_of_degX_eq_zero (Nat.eq_zero_of_le_zero hle)
      have h0 : cur.coeff 0 = 1 := by
        have hlc := hcurM.lcX_eq_one
        rwa [← coeff_degX, Nat.eq_zero_of_le_zero hle] at hlc
      rw [hC, h0, OreExtension.C_one]
    unfold algOneSpecLoop at hres
    simp only [hcur1, ↓reduceDIte] at hres
    injection hres with hnil
    subst hnil
    exact ⟨hcur1.symm, fun _ hm => absurd hm (List.not_mem_nil)⟩
  | succ n ih =>
    intro cur hs hle hcurM hall hres
    unfold algOneSpecLoop at hres
    split_ifs at hres with h1 hEq hLt
    · injection hres with hnil
      subst hnil
      exact ⟨h1.symm, fun _ hm => absurd hm (List.not_mem_nil)⟩
    · injection hres with hsingle
      subst hsingle
      refine ⟨by simp, ?_⟩
      intro h hm
      rw [List.mem_singleton] at hm
      subst hm
      exact ⟨hcurM, hEq, irreducible_of_degX_eq_of_forall_irred_degX hblock hEq hall⟩
    · dsimp only at hres
      split at hres
      · simp at hres
      · rename_i h hfind
        rw [Option.map_eq_some_iff] at hres
        rcases hres with ⟨qs, hq_res, rfl⟩
        have hmem := List.find?_some hfind
        rw [decide_eq_true_eq] at hmem
        set q := rdiv cur h
        have hcur_eq : cur = q * h := by
          have hdiv := rdiv_mul_add_rrem cur h
          rwa [hmem.2.2, add_zero] at hdiv
        have hqM : IsMonic q := isMonic_left_of_mul (hcur_eq ▸ hcurM) hmem.1
        have hdeg_cur : degX cur = degX q + degX h := by
          rw [hcur_eq, degX_mul hqM.ne_zero hmem.1.ne_zero]
        have hq_le : degX q ≤ n := by omega
        have hall_q : ∀ p₁ r p₂ : SpecSkewRing hω hm a,
            q = p₁ * r * p₂ → Irreducible r → degX r = blockDeg := by
          intro p₁ r p₂ hq_fac hr
          exact hall p₁ r (p₂ * h) (by rw [hcur_eq, hq_fac]; simp [mul_assoc]) hr
        have ⟨hqs_prod, hqs_mem⟩ := ih q qs hq_le hqM hall_q hq_res
        have hh_irr : Irreducible h := by
          refine irreducible_of_degX_eq_of_forall_irred_degX hblock hmem.2.1 ?_
          intro p₁ r p₂ hh_fac hr
          exact hall (q * p₁) r p₂ (by rw [hcur_eq, hh_fac]; simp [mul_assoc]) hr
        refine ⟨?_, ?_⟩
        · rw [List.prod_append, List.prod_singleton, hqs_prod, ← hcur_eq]
        · intro x hx
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hxq | rfl
          · exact hqs_mem x hxq
          · exact ⟨hmem.1, hmem.2.1, hh_irr⟩

/-- **Algorithm 6.3** (`alg:onespecialization`, `main.tex:788–831`): factoring a good
specialization `g_a ∈ L_a[x; σ_a]` with block size `d_a` under finite budget
`B_a = (M_a, Q_a, C_a)`. -/
def algOneSpecialization {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g : QuantumPlaneRing K hω hm) (π : QuantumPlaneCenter K m) (a : K)
    [Fact (Irreducible (kummerPoly K m a))]
    (d_a : ℕ) (hd_a : 0 < d_a) (hs_pos : 0 < π.natDegree)
    (budget : OneSpecBudget)
    (propose : SpecSkewRing hω hm a → OneSpecBudget → List (SpecSkewRing hω hm a)) :
    Option (List (SpecSkewRing hω hm a)) :=
  algOneSpecLoop hω hm a (π.natDegree * d_a) (Nat.mul_pos hs_pos hd_a) budget propose
    (specSkewPoly hω hm (a := a) g)

/-- Soundness of **Algorithm 6.3** (`main.tex:821–825`): for a good central specialization `a`
with `d_a = ind(A_a)`, every factorization returned by `algOneSpecialization` is an exact
complete factorization of `g_a` into monic irreducible factors of `x`-degree `s d_a` in `R_a`. -/
theorem algOneSpecialization_sound {K : Type*} [Field K] [NumberField K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g u : QuantumPlaneRing K hω hm} {π : QuantumPlaneCenter K m} {a : 𝓞 K}
    (hg : IsMonic g) (hg_pos : 0 < degX g) (hπM : π.Monic)
    (hπ_mul : qpCentralEmbed hω hm π = u * g)
    (hgood : IsGoodCentralSpec hω hm g u π a)
    [Fact (Irreducible (kummerPoly K m (a : K)))]
    (budget : OneSpecBudget)
    (propose : SpecSkewRing hω hm (a : K) → OneSpecBudget → List (SpecSkewRing hω hm (a : K)))
    (hs : List (SpecSkewRing hω hm (a : K))) :
    let ha : IsCyclicFixed K (sigmaA hω hm (a : K)) m :=
      isCyclicFixed_sigmaA hω hm hgood.s4_kummer
    let hX_a : ¬ Polynomial.X ∣ specCentralPoly K hm (a : K) π :=
      (not_X_dvd_iff_ne_X_of_monic_irreducible
        (specCentralPoly_monic_of_good hπM hgood) hgood.s3_irred).mpr hgood.s3_ne_X
    let d_a := cyclicIndex ha hgood.s3_irred hX_a
    let hd_a : 0 < d_a := by
      have hprop := prop_specialized hω hm hg hg_pos hπM hπ_mul hgood
      have hrm : m / d_a * d_a = m := hprop.2.2.2.2.1
      by_contra h0
      have hd0 : d_a = 0 := by omega
      rw [hd0, mul_zero] at hrm
      omega
    let hs_pos : 0 < π.natDegree := by
      rw [← hgood.s2_deg]
      exact hgood.s3_irred.natDegree_pos
    algOneSpecialization hω hm g π (a : K) d_a hd_a hs_pos budget propose = some hs →
      hs.prod = specSkewPoly hω hm (a := (a : K)) g ∧
      ∀ h ∈ hs, IsMonic h ∧ degX h = π.natDegree * d_a ∧ Irreducible h := by
  intro ha hX_a d_a hd_a hs_pos hres
  have hprop := prop_specialized hω hm hg hg_pos hπM hπ_mul hgood
  have ⟨hg_a_M, _⟩ := isMonic_and_degX_specSkewPoly hω hm (a := (a : K)) hg
  exact algOneSpecLoop_sound hω hm (a : K) (π.natDegree * d_a) (Nat.mul_pos hs_pos hd_a)
    budget propose (specSkewPoly hω hm (a := (a : K)) g) hs hg_a_M hprop.2.2.2.2.2.2 hres

/-- When `deg_x(g_a) = s d_a`, Algorithm 6.3 certifies `g_a` directly as a single irreducible
block `[g_a]`. -/
theorem algOneSpecialization_of_degX_eq {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g : QuantumPlaneRing K hω hm} {π : QuantumPlaneCenter K m} {a : K}
    [Fact (Irreducible (kummerPoly K m a))]
    (d_a : ℕ) (hd_a : 0 < d_a) (hs_pos : 0 < π.natDegree)
    (budget : OneSpecBudget)
    (propose : SpecSkewRing hω hm a → OneSpecBudget → List (SpecSkewRing hω hm a))
    (hdeg : degX (specSkewPoly hω hm (a := a) g) = π.natDegree * d_a) :
    algOneSpecialization hω hm g π a d_a hd_a hs_pos budget propose =
      some [specSkewPoly hω hm (a := a) g] := by
  classical
  have hne1 : specSkewPoly hω hm (a := a) g ≠ 1 := by
    intro h1
    have h0 : degX (specSkewPoly hω hm (a := a) g) = 0 := by rw [h1, degX_one]
    have hpos : 0 < π.natDegree * d_a := Nat.mul_pos hs_pos hd_a
    omega
  unfold algOneSpecialization algOneSpecLoop
  simp [hne1, hdeg]

/-! ### Basis Coordinates in `L_a` and Definition 7.1 (`B`-Compatibility) -/

/-- The `j`-th coordinate `c_{ℓ,j}(a) ∈ K` of the `x^ℓ`-coefficient of `h_a ∈ L_a[x; σ_a]` in the
`K`-power basis `1, θ_a, …, θ_a^{m-1}` (`main.tex:849–855`). -/
def specBasisCoord {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : K}
    (ha_irr : Irreducible (kummerPoly K m a))
    [Fact (Irreducible (kummerPoly K m a))]
    (h_a : SpecSkewRing hω hm a) (ℓ : ℕ) (j : Fin m) : K :=
  let pb := AdjoinRoot.powerBasis ha_irr.ne_zero
  pb.basis.repr (h_a.coeff ℓ)
    ⟨j.1, by change j.1 < (kummerPoly K m a).natDegree; rw [kummerPoly_natDegree K hm a]; exact j.2⟩

/-- Expansion of any coefficient of `h_a ∈ L_a[x; σ_a]` in the `K`-basis `1, θ_a, …, θ_a^{m-1}`. -/
theorem coeff_eq_sum_specBasisCoord {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : K}
    (ha_irr : Irreducible (kummerPoly K m a))
    [Fact (Irreducible (kummerPoly K m a))]
    (h_a : SpecSkewRing hω hm a) (ℓ : ℕ) :
    h_a.coeff ℓ = ∑ j : Fin m,
      algebraMap K (KummerField K m a) (specBasisCoord hω hm ha_irr h_a ℓ j) *
        theta K m a ^ (j : ℕ) := by
  let pb := AdjoinRoot.powerBasis ha_irr.ne_zero
  have hdim : pb.dim = m := by
    change (kummerPoly K m a).natDegree = m
    exact kummerPoly_natDegree K hm a
  have hgen : pb.gen = theta K m a := powerBasis_gen_eq_theta K m a ha_irr.ne_zero
  have hsum := pb.basis.sum_repr (h_a.coeff ℓ)
  rw [← hsum]
  refine Finset.sum_equiv (finCongr hdim) (by simp) fun i _ => ?_
  rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
  simp only [pb, specBasisCoord, finCongr_apply, Fin.val_cast]

/-- Uniqueness of coordinates in the `K`-basis `1, θ_a, …, θ_a^{m-1}` of `L_a`. -/
theorem specBasisCoord_unique {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : K}
    (ha_irr : Irreducible (kummerPoly K m a))
    [Fact (Irreducible (kummerPoly K m a))]
    {h_a : SpecSkewRing hω hm a} {ℓ : ℕ} {c : Fin m → K}
    (hc : h_a.coeff ℓ = ∑ j : Fin m,
      algebraMap K (KummerField K m a) (c j) * theta K m a ^ (j : ℕ)) :
    ∀ j : Fin m, specBasisCoord hω hm ha_irr h_a ℓ j = c j := by
  let pb := AdjoinRoot.powerBasis ha_irr.ne_zero
  have hdim : pb.dim = m := kummerPoly_natDegree K hm a
  have hgen : pb.gen = theta K m a := powerBasis_gen_eq_theta K m a ha_irr.ne_zero
  intro j
  have hlin : h_a.coeff ℓ = ∑ i : Fin pb.dim, c (finCongr hdim i) • pb.basis i := by
    rw [hc]
    symm
    refine Finset.sum_equiv (finCongr hdim) (by simp) fun i _ => ?_
    rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
    simp only [finCongr_apply, Fin.val_cast]
  have hrepr := congrArg (fun x => pb.basis.repr x ⟨j.1, hdim.symm ▸ j.2⟩) hlin
  rw [map_sum] at hrepr
  have hfs : ∀ (s : Finset (Fin pb.dim)) (f : Fin pb.dim → Fin pb.dim →₀ K) (a : Fin pb.dim),
      (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
    intro s f a; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.add_apply, ih]
  rw [hfs, Finset.sum_eq_single (⟨j.1, hdim.symm ▸ j.2⟩ : Fin pb.dim)] at hrepr
  · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hrepr
    simpa [specBasisCoord, finCongr_apply] using hrepr
  · intro i _ hi
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_of_ne (Ne.symm hi), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact interpolation identity `c_{ℓ,j}(T)|_{T=a} = c_{ℓ,j}(a)` (`main.tex:864`) for any
specialized skew polynomial `h_a = specSkewPoly h`. -/
theorem specBasisCoord_specSkewPoly {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {a : K}
    (ha_irr : Irreducible (kummerPoly K m a))
    [Fact (Irreducible (kummerPoly K m a))]
    (h : QuantumPlaneRing K hω hm) (ℓ : ℕ) (j : Fin m) :
    specBasisCoord hω hm ha_irr (specSkewPoly hω hm (a := a) h) ℓ j =
      evalRatFuncAt K a (basisCoord K hm (h.coeff ℓ) j) :=
  specBasisCoord_unique hω hm ha_irr (coeff_specSkewPoly hω hm h ℓ) j

/-- **Definition 7.1** (`def:Bcompat`, `main.tex:868–877`): for fixed candidate degree `e` and
degree bound `B`, a family of specialized factors `h_{a_i} ∈ L_{a_i}[x; σ_{a_i}]` is
*`B`-compatible* if for every `ℓ < e` and `0 ≤ j < m`, the values `(a_i, c_{ℓ,j}(a_i))`
interpolate a rational function `P(T) / Q(T) ∈ K(T)` with `deg P ≤ B` and `deg Q ≤ B`. -/
def IsBCompatible {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {ι : Type*} (pts : ι → K)
    (h_irr : ∀ i : ι, Irreducible (kummerPoly K m (pts i)))
    (hs : ∀ i : ι, have : Fact (Irreducible (kummerPoly K m (pts i))) := ⟨h_irr i⟩;
      SpecSkewRing hω hm (pts i))
    (e B : ℕ) : Prop :=
  ∀ ℓ < e, ∀ j : Fin m,
    ∃ P Q : K[X], P.natDegree ≤ B ∧ Q.natDegree ≤ B ∧
      ∀ i : ι, Q.eval (pts i) ≠ 0 ∧
        have : Fact (Irreducible (kummerPoly K m (pts i))) := ⟨h_irr i⟩
        P.eval (pts i) / Q.eval (pts i) = specBasisCoord hω hm (h_irr i) (hs i) ℓ j

/-- Any true global factor `h ∈ K(t)[x; σ]` whose lower `T`-coordinates have numerator and
denominator degrees `≤ B` and no pole at any `pts i` specializes to a `B`-compatible family. -/
theorem isBCompatible_of_specSkewPoly {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {ι : Type*} (pts : ι → K)
    (h_irr : ∀ i : ι, Irreducible (kummerPoly K m (pts i)))
    (h : QuantumPlaneRing K hω hm) (e B : ℕ)
    (hdeg : ∀ ℓ < e, ∀ j : Fin m,
      (basisCoord K hm (h.coeff ℓ) j).num.natDegree ≤ B ∧
      (basisCoord K hm (h.coeff ℓ) j).denom.natDegree ≤ B ∧
      ∀ i : ι, (basisCoord K hm (h.coeff ℓ) j).denom.eval (pts i) ≠ 0) :
    IsBCompatible hω hm pts h_irr
      (fun i =>
        have : Fact (Irreducible (kummerPoly K m (pts i))) := ⟨h_irr i⟩
        specSkewPoly hω hm (a := pts i) h) e B := by
  intro ℓ hℓ j
  set r := basisCoord K hm (h.coeff ℓ) j
  obtain ⟨hP, hQ, hne⟩ := hdeg ℓ hℓ j
  refine ⟨r.num, r.denom, hP, hQ, fun i => ⟨hne i, ?_⟩⟩
  have : Fact (Irreducible (kummerPoly K m (pts i))) := ⟨h_irr i⟩
  rw [specBasisCoord_specSkewPoly hω hm (h_irr i) h ℓ j, evalRatFuncAt_eq_div K (pts i) r]

/-! ### Candidate Reconstruction and Algorithm 7.2 (Lifting from Specializations) -/

/-- Reconstruct a monic candidate `h_hat = x^e + ∑_{ℓ < e} (∑_{j < m} c_{ℓ,j}(T) t^j) x^ℓ`
in `K(t)[x; σ]` from lower rational coefficient functions `c_{ℓ,j}(T) ∈ K(T)`
(`main.tex:924–929`). -/
def reconstructCandidate {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (e : ℕ) (c : Fin e → Fin m → RatFunc K) : QuantumPlaneRing K hω hm :=
  (OreExtension.X : QuantumPlaneRing K hω hm) ^ e +
    ∑ ℓ : Fin e, OreExtension.monomial ℓ.1
      (∑ j : Fin m,
        ((centralBaseEquivRatFunc K hm (c ℓ j) : CentralBase K m) : RatFunc K) *
          (RatFunc.X : RatFunc K) ^ j.1)

theorem coeff_reconstructCandidate {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (e : ℕ) (c : Fin e → Fin m → RatFunc K) (n : ℕ) :
    (reconstructCandidate hω hm e c).coeff n =
      if hn : n < e then
        ∑ j : Fin m,
          ((centralBaseEquivRatFunc K hm (c ⟨n, hn⟩ j) : CentralBase K m) : RatFunc K) *
            (RatFunc.X : RatFunc K) ^ j.1
      else if n = e then 1 else 0 := by
  rw [reconstructCandidate, OreExtension.coeff_add, OreExtension.finsetSum_coeff]
  have hXpow : ((OreExtension.X : QuantumPlaneRing K hω hm) ^ e).coeff n =
      if n = e then 1 else 0 := by
    rw [← one_mul ((OreExtension.X : QuantumPlaneRing K hω hm) ^ e), ← OreExtension.C_one,
      OreExtension.C_mul_X_pow_eq_monomial, OreExtension.coeff_monomial]
    by_cases hne : e = n
    · subst hne; simp
    · simp [hne, Ne.symm hne]
  rw [hXpow]
  by_cases hn : n < e
  · have hne' : n ≠ e := by omega
    simp only [hn, hne', ↓reduceDIte, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp [OreExtension.coeff_monomial]
    · intro ℓ _ hℓ
      have hℓn : ℓ.1 ≠ n := fun heq => hℓ (Fin.ext heq)
      simp [OreExtension.coeff_monomial, hℓn]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hn, ↓reduceDIte]
    rw [Finset.sum_eq_zero fun ℓ _ => by
      have hℓn : ℓ.1 ≠ n := by have := ℓ.2; omega
      simp [OreExtension.coeff_monomial, hℓn], add_zero]

theorem isMonic_and_degX_reconstructCandidate {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (e : ℕ) (c : Fin e → Fin m → RatFunc K) :
    IsMonic (reconstructCandidate hω hm e c) ∧ degX (reconstructCandidate hω hm e c) = e := by
  have hle : degX (reconstructCandidate hω hm e c) ≤ e := by
    rw [degX_le_iff]
    intro n hn
    have h1 : ¬ n < e := by omega
    have h2 : n ≠ e := by omega
    simp [coeff_reconstructCandidate, h1, h2]
  have htop : (reconstructCandidate hω hm e c).coeff e = 1 := by
    simp [coeff_reconstructCandidate]
  have hge : e ≤ degX (reconstructCandidate hω hm e c) :=
    le_degX_of_coeff_ne_zero (by rw [htop]; exact one_ne_zero)
  have hdeg : degX (reconstructCandidate hω hm e c) = e := le_antisymm hle hge
  exact ⟨by rw [isMonic_iff, ← coeff_degX, hdeg, htop], hdeg⟩

/-- Admissible candidate factor degrees `e = s d` with `d ∣ m`, `s d ∣ n_g`, and `s d < n_g`
(Step (1) of Algorithm 7.2, `main.tex:902`). -/
def admissibleLiftDegrees (m s n_g : ℕ) : List ℕ :=
  ((List.range (m + 1)).filter fun d =>
    decide (0 < d ∧ d ∣ m ∧ (s * d) ∣ n_g ∧ s * d < n_g)).map (s * ·)

/-- Single splitting step of Algorithm 7.2: searches admissible degrees `e = s d < degX g` and
tests up to `budget.C_tup` reconstructed monic candidates `h_hat` by exact right division
`rrem g h_hat = 0`. Returns `(rdiv g h_hat, h_hat)` on the first certified hit. -/
def algLiftStep {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g : QuantumPlaneRing K hω hm) (s : ℕ) (budget : LiftBudget)
    (proposeLift : QuantumPlaneRing K hω hm → (e : ℕ) → LiftBudget →
      List (Fin e → Fin m → RatFunc K)) :
    Option (QuantumPlaneRing K hω hm × QuantumPlaneRing K hω hm) := by
  classical
  exact (admissibleLiftDegrees m s (degX g)).findSome? fun e =>
    if he : 0 < e ∧ e < degX g then
      let cands := (proposeLift g e budget).take budget.C_tup
      cands.findSome? fun c =>
        let h_hat := reconstructCandidate hω hm e c
        if rrem g h_hat = 0 then some (rdiv g h_hat, h_hat) else none
    else none

theorem algLiftStep_sound {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {g q h : QuantumPlaneRing K hω hm} {s : ℕ} {budget : LiftBudget}
    {proposeLift : QuantumPlaneRing K hω hm → (e : ℕ) → LiftBudget →
      List (Fin e → Fin m → RatFunc K)}
    (hg : IsMonic g)
    (hres : algLiftStep hω hm g s budget proposeLift = some (q, h)) :
    g = q * h ∧ IsMonic q ∧ IsMonic h ∧ 0 < degX q ∧ degX q < degX g ∧
      0 < degX h ∧ degX h < degX g := by
  classical
  unfold algLiftStep at hres
  rw [List.findSome?_eq_some_iff] at hres
  rcases hres with ⟨l₁, e, l₂, _, hfound, _⟩
  by_cases he : 0 < e ∧ e < degX g
  · simp only [he, and_self, ↓reduceDIte] at hfound
    rw [List.findSome?_eq_some_iff] at hfound
    rcases hfound with ⟨c₁, c, c₂, _, hc, _⟩
    by_cases hrem : rrem g (reconstructCandidate hω hm e c) = 0
    · simp only [hrem, ↓reduceIte] at hc
      injection hc with hp
      have hq_eq : q = rdiv g (reconstructCandidate hω hm e c) := (Prod.mk.inj hp).1.symm
      have hh_eq : h = reconstructCandidate hω hm e c := (Prod.mk.inj hp).2.symm
      subst hq_eq; subst hh_eq
      have ⟨hhM, hh_deg⟩ := isMonic_and_degX_reconstructCandidate hω hm e c
      have hmul : g = rdiv g (reconstructCandidate hω hm e c) *
          reconstructCandidate hω hm e c := by
        have hdiv := rdiv_mul_add_rrem g (reconstructCandidate hω hm e c)
        rwa [hrem, add_zero] at hdiv
      have hqM : IsMonic (rdiv g (reconstructCandidate hω hm e c)) :=
        isMonic_left_of_mul (hmul ▸ hg) hhM
      have hdeg_sum : degX g = degX (rdiv g (reconstructCandidate hω hm e c)) +
          degX (reconstructCandidate hω hm e c) := by
        conv_lhs => rw [hmul]
        exact degX_mul hqM.ne_zero hhM.ne_zero
      exact ⟨hmul, hqM, hhM, by omega, by omega, by omega, by omega⟩
    · simp only [hrem, ↓reduceIte] at hc
      cases hc
  · simp [he] at hfound

/-- **Algorithm 7.2** (`alg:lift`, `main.tex:890–943`): given an irreducible-bound monic input `g`,
an irreducibility certifier `isCert`, central-bound degree `s`, lifting budget `B_lift`, and a
bounded rational-reconstruction candidate proposer `proposeLift` (built from `B`-compatible
specialized factor tuples), recursively splits `g` by exact right-division certification until
every factor is certified irreducible or the finite budget is exhausted. -/
def algLift {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (isCert : QuantumPlaneRing K hω hm → Bool)
    (s : ℕ) (budget : LiftBudget)
    (proposeLift : QuantumPlaneRing K hω hm → (e : ℕ) → LiftBudget →
      List (Fin e → Fin m → RatFunc K))
    (g : QuantumPlaneRing K hω hm) : Option (List (QuantumPlaneRing K hω hm)) := by
  classical
  if isCert g then
    exact some [g]
  else if hM : IsMonic g then
    match hstep : algLiftStep hω hm g s budget proposeLift with
    | none => exact none
    | some (q, h) =>
      have hlt_q : degX q < degX g := (algLiftStep_sound hω hm hM hstep).2.2.2.2.1
      have hlt_h : degX h < degX g := (algLiftStep_sound hω hm hM hstep).2.2.2.2.2.2
      match algLift hω hm isCert s budget proposeLift q,
            algLift hω hm isCert s budget proposeLift h with
      | some qs, some hs => exact some (qs ++ hs)
      | _, _ => exact none
  else
    exact none
termination_by degX g

/-- Soundness of **Algorithm 7.2**: whenever `algLift` returns `some hs` on a monic input `g`,
`hs.prod = g` and every factor `h ∈ hs` is monic and certified by `isCert`. -/
theorem algLift_sound {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (isCert : QuantumPlaneRing K hω hm → Bool)
    (s : ℕ) (budget : LiftBudget)
    (proposeLift : QuantumPlaneRing K hω hm → (e : ℕ) → LiftBudget →
      List (Fin e → Fin m → RatFunc K))
    {g : QuantumPlaneRing K hω hm} {hs : List (QuantumPlaneRing K hω hm)}
    (hg : IsMonic g)
    (hres : algLift hω hm isCert s budget proposeLift g = some hs) :
    hs.prod = g ∧ ∀ h ∈ hs, IsMonic h ∧ isCert h = true := by
  suffices ∀ n : ℕ, ∀ g hs, degX g ≤ n → IsMonic g →
      algLift hω hm isCert s budget proposeLift g = some hs →
      hs.prod = g ∧ ∀ h ∈ hs, IsMonic h ∧ isCert h = true from
    this (degX g) g hs le_rfl hg hres
  intro n
  induction n with
  | zero =>
    intro g hs hle hgM hres
    unfold algLift at hres
    split_ifs at hres with hcert
    · injection hres with h1; subst h1
      exact ⟨by simp, fun h hm => by rw [List.mem_singleton] at hm; subst hm; exact ⟨hgM, hcert⟩⟩
    · split at hres
      · simp at hres
      · rename_i q h hstep
        have hlt := (algLiftStep_sound hω hm hgM hstep).2.2.2.2.1
        omega
  | succ n ih =>
    intro g hs hle hgM hres
    unfold algLift at hres
    split_ifs at hres with hcert
    · injection hres with h1; subst h1
      exact ⟨by simp, fun h hm => by rw [List.mem_singleton] at hm; subst hm; exact ⟨hgM, hcert⟩⟩
    · split at hres
      · simp at hres
      · rename_i q h hstep
        have hsound := algLiftStep_sound hω hm hgM hstep
        split at hres
        · rename_i qs rs hq hh
          injection hres with hEq
          subst hEq
          have ⟨hqs_prod, hqs_all⟩ := ih q qs (by omega) hsound.2.1 hq
          have ⟨hrs_prod, hrs_all⟩ := ih h rs (by omega) hsound.2.2.1 hh
          refine ⟨by rw [List.prod_append, hqs_prod, hrs_prod, ← hsound.1], fun x hx => ?_⟩
          rw [List.mem_append] at hx
          exact hx.elim (hqs_all x) (hrs_all x)
        · simp at hres

/-! ### Algorithm 8.1 (Two-Level Modular Factorization) and Theorem 8.2 -/

/-- Exact irreducibility certification predicate of Algorithm 8.1 (`main.tex:1000–1003, 1031–1033`):
a factor `g ∈ K(t)[x; σ]` is certified irreducible if it is either the degree-one factor `x`,
passes the maximal-bound-degree test of Corollary 3.2 (`cor_maxdeg`), or passes the norm
prefilter of Proposition 4.3 (`prop_normprefilter`). -/
def IsCertifiedIrreducible {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) (g : QuantumPlaneRing K hω hm) : Prop :=
  g = (OreExtension.X : QuantumPlaneRing K hω hm) ∨
  (IsMonic g ∧
    ((Irreducible (monicBound (isCyclicFixed_dilationAut hω hm) g) ∧
      monicBound (isCyclicFixed_dilationAut hω hm) g ≠ Polynomial.X ∧
      degX (qpCentralEmbed hω hm (monicBound (isCyclicFixed_dilationAut hω hm) g)) =
        m * degX g) ∨
     Irreducible (commMonicAssociate (qpReducedNorm hω hm g))))

/-- Every certified-irreducible polynomial is monic and irreducible in `K(t)[x; σ]`. -/
theorem isMonic_and_irreducible_of_isCertifiedIrreducible {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {g : QuantumPlaneRing K hω hm}
    (hcert : IsCertifiedIrreducible hω hm g) :
    IsMonic g ∧ Irreducible g := by
  rcases hcert with rfl | ⟨hgM, hcor | hnorm⟩
  · exact ⟨isMonic_X, irreducible_X⟩
  · exact ⟨hgM, cor_maxdeg hω hm hgM rfl hcor.1 hcor.2.1 hcor.2.2⟩
  · exact ⟨hgM, prop_normprefilter hω hm hgM hnorm⟩

theorem isCertifiedIrreducible_of_maxdeg {K : Type*} [Field K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m) {g : QuantumPlaneRing K hω hm}
    (hgM : IsMonic g)
    (hπ : Irreducible (monicBound (isCyclicFixed_dilationAut hω hm) g))
    (hπ_ne_X : monicBound (isCyclicFixed_dilationAut hω hm) g ≠ Polynomial.X)
    (hdeg : degX (qpCentralEmbed hω hm (monicBound (isCyclicFixed_dilationAut hω hm) g)) =
      m * degX g) :
    IsCertifiedIrreducible hω hm g :=
  Or.inr ⟨hgM, Or.inl ⟨hπ, hπ_ne_X, hdeg⟩⟩

/-- Auxiliary helper: map an optional list-returning function over a list and flatten if all
succeed. -/
private def mapMFlatten {α β : Type*} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: t =>
    match f a, mapMFlatten f t with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none

private theorem mapMFlatten_sound {α β : Type*} [Monoid β]
    {f : α → Option (List β)} {l : List α} {out : List β}
    {P : α → Prop} {Q : β → Prop} {val : α → β}
    (hP : ∀ a ∈ l, P a)
    (hf : ∀ a xs, P a → f a = some xs → xs.prod = val a ∧ ∀ b ∈ xs, Q b)
    (hres : mapMFlatten f l = some out) :
    out.prod = (l.map val).prod ∧ ∀ b ∈ out, Q b := by
  induction l generalizing out with
  | nil =>
    simp only [mapMFlatten, Option.some.injEq] at hres
    subst hres
    exact ⟨rfl, fun _ hm => absurd hm List.not_mem_nil⟩
  | cons a t ih =>
    simp only [mapMFlatten] at hres
    cases ha : f a with
    | none => simp [ha] at hres
    | some xs =>
      cases ht : mapMFlatten f t with
      | none => simp [ha, ht] at hres
      | some ys =>
        simp only [ha, ht, Option.some.injEq] at hres
        subst hres
        have ⟨hx_prod, hx_Q⟩ := hf a xs (hP a List.mem_cons_self) ha
        have ⟨hy_prod, hy_Q⟩ := ih (fun x hx => hP x (List.mem_cons_of_mem a hx)) ht
        refine ⟨by rw [List.prod_append, hx_prod, hy_prod, List.map_cons, List.prod_cons], ?_⟩
        intro b hb
        rw [List.mem_append] at hb
        exact hb.elim (hx_Q b) (hy_Q b)

/-- **Algorithm 8.1** (`alg:full`, `main.tex:973–1023`): two-level modular factorization in the
quantum plane `K(t)[x; σ]`. Given a nonzero input `F_in`, a global search budget `B`, and a
lifting candidate proposer `proposeLift` (constructed from the specialized factorizations returned
by Algorithm 6.3 over `B.specRange` using `B.specBudgets`), it normalizes `F_in = C λ * f`, splits
`f` into irreducible-bound pieces via Algorithm 4.1 (`algCentral`), tests each piece with
Corollary 3.2 and Proposition 4.3, and runs Algorithm 7.2 (`algLift`) on remaining pieces. -/
def algFull {K : Type*} [Field K] [NumberField K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (budget : GlobalBudget K)
    (proposeLift : QuantumPlaneRing K hω hm → (e : ℕ) → LiftBudget →
      List (Fin e → Fin m → RatFunc K))
    (F_in : QuantumPlaneRing K hω hm) :
    Option (RatFunc K × List (QuantumPlaneRing K hω hm)) := by
  classical
  let (lam, f) := normalizeInput F_in
  let pieces := algCentral hω hm f
  let isCert : QuantumPlaneRing K hω hm → Bool :=
    fun g => decide (IsCertifiedIrreducible hω hm g)
  let factorPiece : QuantumPlaneRing K hω hm → Option (List (QuantumPlaneRing K hω hm)) :=
    fun g =>
      if isCert g then some [g]
      else algLift hω hm isCert (monicBound (isCyclicFixed_dilationAut hω hm) g).natDegree
        budget.liftBudget proposeLift g
  exact (mapMFlatten factorPiece pieces).map fun hs => (lam, hs)

/-- **Theorem 8.2** (`main.tex:1025–1051`): every factorization returned by **Algorithm 8.1**
(`algFull`) is correct: if `algFull` returns `some (λ, hs)` on a nonzero input `F_in`, then
`λ ≠ 0`, `F_in = C λ * hs.prod` in `K(t)[x; σ]`, and every factor `h ∈ hs` is monic, irreducible
in `K(t)[x; σ]`, and explicitly certified either as `x` or by Corollary 3.2 or
Proposition 4.3. -/
theorem thm_algFull_correct {K : Type*} [Field K] [NumberField K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (budget : GlobalBudget K)
    (proposeLift : QuantumPlaneRing K hω hm → (e : ℕ) → LiftBudget →
      List (Fin e → Fin m → RatFunc K))
    {F_in : QuantumPlaneRing K hω hm} (hF : F_in ≠ 0)
    {lam : RatFunc K} {hs : List (QuantumPlaneRing K hω hm)}
    (hres : algFull hω hm budget proposeLift F_in = some (lam, hs)) :
    lam ≠ 0 ∧
    F_in = OreExtension.C lam * hs.prod ∧
    ∀ h ∈ hs, IsMonic h ∧ Irreducible h ∧ IsCertifiedIrreducible hω hm h := by
  classical
  unfold algFull at hres
  simp only [Option.map_eq_some_iff] at hres
  rcases hres with ⟨hs', hflat, hpair⟩
  have hlam_eq : (normalizeInput F_in).1 = lam := (Prod.mk.inj hpair).1
  have hhs_eq : hs' = hs := (Prod.mk.inj hpair).2
  subst hlam_eq; subst hhs_eq
  obtain ⟨hlam0, hfM, hF_eq⟩ := normalizeInput_spec hF
  obtain ⟨hcent_prod, hcent_pieces⟩ := prop_centralcorrect hω hm hfM
  have hpiece_monic : ∀ g ∈ algCentral hω hm (normalizeInput F_in).2, IsMonic g := by
    intro g hg
    rcases hcent_pieces g hg with rfl | ⟨hgM, _, _⟩
    · exact isMonic_X
    · exact hgM
  have ⟨hprod_eq, hall⟩ :=
    mapMFlatten_sound (P := IsMonic)
      (Q := fun h => IsMonic h ∧ Irreducible h ∧ IsCertifiedIrreducible hω hm h)
      (val := id) hpiece_monic
      (fun g xs hgM hgx => by
        split_ifs at hgx with hcert
        · injection hgx with h1; subst h1
          have hci : IsCertifiedIrreducible hω hm g := decide_eq_true_eq.mp hcert
          have ⟨_, hirr⟩ := isMonic_and_irreducible_of_isCertifiedIrreducible hω hm hci
          refine ⟨by simp, fun h hm => ?_⟩
          rw [List.mem_singleton] at hm; subst hm
          exact ⟨hgM, hirr, hci⟩
        · have ⟨hlift_prod, hlift_all⟩ := algLift_sound hω hm _ _ _ _ hgM hgx
          refine ⟨hlift_prod, fun h hmem => ?_⟩
          have ⟨hhM, hhc⟩ := hlift_all h hmem
          have hci : IsCertifiedIrreducible hω hm h := decide_eq_true_eq.mp hhc
          have ⟨_, hirr⟩ := isMonic_and_irreducible_of_isCertifiedIrreducible hω hm hci
          exact ⟨hhM, hirr, hci⟩)
      hflat
  rw [List.map_id, hcent_prod] at hprod_eq
  exact ⟨hlam0, by rw [hprod_eq]; exact hF_eq, hall⟩

/-- On a monic certified-irreducible input `g`, Algorithm 8.1 terminates immediately with
`some (1, [g])`. -/
theorem algFull_of_monic_certified {K : Type*} [Field K] [NumberField K] {ω : K} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (budget : GlobalBudget K)
    (proposeLift : QuantumPlaneRing K hω hm → (e : ℕ) → LiftBudget →
      List (Fin e → Fin m → RatFunc K))
    {g : QuantumPlaneRing K hω hm}
    (hcert : IsCertifiedIrreducible hω hm g) :
    algFull hω hm budget proposeLift g = some (1, [g]) := by
  classical
  have ⟨hgM, hirr⟩ := isMonic_and_irreducible_of_isCertifiedIrreducible hω hm hcert
  have hnorm : normalizeInput g = (1, g) := by
    have hspec := normalizeInput_spec hgM.ne_zero
    have hlc : (normalizeInput g).1 = 1 := by
      have := congrArg lcX hspec.2.2
      rw [hgM.lcX_eq_one, lcX_mul, lcX_C, hspec.2.1.lcX_eq_one, map_one, mul_one] at this
      exact this.symm
    have hma : (normalizeInput g).2 = g := by
      have h1 := hspec.2.2
      rw [hlc, OreExtension.C_one, one_mul] at h1
      exact h1.symm
    exact Prod.ext hlc hma
  have hcent : algCentral hω hm g = [g] := by
    obtain ⟨hprod, hmem⟩ := prop_centralcorrect hω hm hgM
    have hne0 : algCentral hω hm g ≠ [] := by
      intro hnil; rw [hnil, List.prod_nil] at hprod
      have hdeg0 : degX g = 0 := by rw [← hprod, degX_one]
      have hpos := (irreducible_iff_no_proper_rightDvd.mp hirr).1
      omega
    cases hcs : algCentral hω hm g with
    | nil => exact absurd hcs hne0
    | cons p t =>
      rw [hcs] at hprod hmem
      rw [List.prod_cons] at hprod
      have hpM : IsMonic p := (hmem p List.mem_cons_self).elim (fun e => e ▸ isMonic_X) (·.1)
      have hp_pos : 0 < degX p := by
        rcases hmem p List.mem_cons_self with rfl | ⟨_, hpπ, _⟩
        · rw [degX_X]; decide
        · exact degX_pos_of_irreducible_monicBound _ hpM.ne_zero rfl hpπ
      rcases hirr.isUnit_or_isUnit hprod.symm with hpu | htu
      · have h0 := (isUnit_iff_degX_eq_zero.mp hpu).2; omega
      · have ht1 : t.prod = 1 :=
          eq_one_of_isMonic_of_degX_eq_zero
            (isMonic_list_prod fun q hq =>
              (hmem q (List.mem_cons_of_mem p hq)).elim (fun e => e ▸ isMonic_X) (·.1))
            (isUnit_iff_degX_eq_zero.mp htu).2
        have ht_nil : t = [] := by
          cases t with
          | nil => rfl
          | cons q r =>
            exfalso
            have hqM : IsMonic q :=
              (hmem q (List.mem_cons_of_mem p List.mem_cons_self)).elim
                (fun e => e ▸ isMonic_X) (·.1)
            have hq_pos : 0 < degX q := by
              rcases hmem q (List.mem_cons_of_mem p List.mem_cons_self) with rfl | ⟨_, hqπ, _⟩
              · rw [degX_X]; decide
              · exact degX_pos_of_irreducible_monicBound _ hqM.ne_zero rfl hqπ
            have hr0 : r.prod ≠ 0 :=
              (isMonic_list_prod fun x hx =>
                (hmem x (List.mem_cons_of_mem p (List.mem_cons_of_mem q hx))).elim
                  (fun e => e ▸ isMonic_X) (·.1)).ne_zero
            have h0 : degX (q * r.prod) = 0 := by rw [← List.prod_cons, ht1, degX_one]
            rw [degX_mul hqM.ne_zero hr0] at h0
            omega
        subst ht_nil
        simp only [List.prod_nil, mul_one] at hprod
        rw [hprod]
  unfold algFull
  simp only [hnorm, hcent, hcert, decide_true, ↓reduceIte, mapMFlatten, List.append_nil,
    Option.map_some]

end

end ModularAlgorithms

end Papers.arxiv_2607_02751
