module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilia Pirashvili, "n-ary elliptic groups,
   rings, and primes in arithmetic progressions", arXiv:2605.16974,
   https://arxiv.org/abs/2605.16974. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16974.Rings
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Localization.Basic

/-!
# Standard `n`-ary Elliptic Rings `NEll n R` and Norm Arithmetic

This module formalizes Sections 4 and 5 (`sec:nary_rings`, `sec:arith_R`) of Ilia Pirashvili's
preprint `arXiv:2605.16974`:

## Source correspondence & declarations

- **Section 4.1 (`sec:nary_rings_def`)**: `NEll n R`, `NaryEllipticRing n (NEll n R)`, and
  functoriality `NEll.map` (`NEll.map_id`, `NEll.map_comp`) on `RingHom`s.
- **Section 4.2 (`sec:role_of_r_nary_rings`)**: Parametric `ParamNEll` classification
  (`ParamNEll.distrib_right_iff`: `λ * r = n + 1`), isomorphism `NEll.equivOfUnit` (`a ↦ r * a`)
  for `r : Rˣ`, and the dual `n`-ary ring `dualNaryEllipticRing` (`r = n + 1, λ = 1`).
- **Section 4.3**: The norm map `sigmaVal n : NEll n R → R` (`Σₙ(a) = 1 - (n + 1) * a`),
  multiplicativity `sigmaHom` (`lem:mult`), and sum identity `sigmaVal_add_sigmaVal_one_sub`
  (`lem:sum`).
- **Section 4.4**: Sharp injectivity of `sigmaVal` under `IsSMulRegular R (n + 1)`
  (`lem:sigma_image`), degenerate `n + 1 = 0` equivalence
  `mulEquivMultiplicativeOfNatCastEqZero` (`(NEll n R, ∘ₙ, 0) ≃* Multiplicative R`), and the
  absorbing element `z = (n + 1)⁻¹` (`le:zero`).
- **Section 4.5**: Product isomorphism `NEll n (R × S) ≃ NEll n R × NEll n S` (`prodEquiv`),
  unit characterization `localization_unit_iff`, and sharp `∘ₙ`-localization
  (`locNaryEllipticRing`, `locToNEllEquiv`, `localization_naryEllipticRingEquiv`) when
  `T ⊆ im(Σₙ)` (repaired localization isomorphism).
- **Section 4.6 (`sec:ideals_nEl`)**: Norm divisibility `circDvd_iff_sigmaVal_dvd` and explicit
  witness `circDvd_witness_of_sigmaVal_dvd` (`lem:norm_div`), ideal lifting `liftIdeal`
  (`J(fa) = Σₙ⁻¹(fa)`, `prop:J_ideal`), `liftIdeal_bot_nonempty_iff` and
  `liftIdeal_bot_eq_singleton_of_isUnit` (`prop:J_ideal_obs`), and prime ideal preservation
  `isNaryPrimeIdeal_liftIdeal` (`prop:J_prime`).
- **Section 5 (`sec:arith_R`)**: Units `isCircUnit_iff_isUnit_sigmaVal` (`le:units_general`) and
  `unitsSigmaHom`, cancellativity via `Σₙ` (`lem:cancel_sigma`, `prop:cancel_char`),
  `∘ₙ`-primes and `∘ₙ`-irreducibles (`prop:prime_general`, `cor:prime_suff`, `lem:coprime`,
  `isNaryPrime_iff_irreducible_sigmaVal`), and idempotents (`isCircIdempotent_iff`,
  `inv_natCast_isCircIdempotent`).
-/

@[expose] public section

namespace Papers.arxiv_2605_16974

open NaryEllipticGroup NaryEllipticRing

/-! ### Standard `n`-ary Elliptic Ring `NEll n R` -/

/-- The standard `n`-ary elliptic ring `nEll(R)` over a commutative ring `R`, defined for
`n ≥ 2` (`[Fact (2 ≤ n)]`) as a type wrapper around `R`. -/
structure NEll (n : ℕ) (R : Type*) where
  /-- The underlying element of `R`. -/
  val : R
  deriving DecidableEq

namespace NEll

@[ext]
theorem ext {n : ℕ} {R : Type*} {a b : NEll n R} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

/-- The `n`-ary operation on `NEll n R`: `a₁ * ... * aₙ := 1 - ∑ i, a i`. -/
def opFun (n : ℕ) {R : Type*} [CommRing R] (a : Fin n → NEll n R) : NEll n R :=
  ⟨1 - ∑ i : Fin n, (a i).val⟩

/-- The `∘ₙ` multiplication on `NEll n R`: `a ∘ₙ b := a + b - (n + 1) * a * b`. -/
def circFun (n : ℕ) {R : Type*} [CommRing R] (a b : NEll n R) : NEll n R :=
  ⟨a.val + b.val - ((n + 1 : ℕ) : R) * a.val * b.val⟩

private theorem sum_consN_val {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (s : NEll n R) (a : Fin (n - 1) → NEll n R) :
    (∑ i : Fin n, (consN hn s a i).val) = s.val + ∑ j : Fin (n - 1), (a j).val := by
  have h := sum_consN hn s.val (fun j ↦ (a j).val)
  have hcomp : (fun i ↦ (consN hn s a i).val) = consN hn s.val (fun j ↦ (a j).val) :=
    comp_consN NEll.val hn s a
  calc
    (∑ i : Fin n, (consN hn s a i).val)
      = ∑ i : Fin n, consN hn s.val (fun j ↦ (a j).val) i := by simp only [hcomp]
    _ = s.val + ∑ j : Fin (n - 1), (a j).val := h

private theorem sum_snocN_val {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n)
    (a : Fin (n - 1) → NEll n R) (s : NEll n R) :
    (∑ i : Fin n, (snocN hn a s i).val) = (∑ j : Fin (n - 1), (a j).val) + s.val := by
  have h := sum_snocN hn (fun j ↦ (a j).val) s.val
  have hcomp : (fun i ↦ (snocN hn a s i).val) = snocN hn (fun j ↦ (a j).val) s.val :=
    comp_snocN NEll.val hn a s
  calc
    (∑ i : Fin n, (snocN hn a s i).val)
      = ∑ i : Fin n, snocN hn (fun j ↦ (a j).val) s.val i := by simp only [hcomp]
    _ = (∑ j : Fin (n - 1), (a j).val) + s.val := h

/-- For any commutative ring `R` and `n ≥ 2`, `(NEll n R, *ₙ, ∘ₙ, 0)` is an `n`-ary elliptic ring.
-/
instance instNaryEllipticRing (n : ℕ) (R : Type*) [CommRing R] [hn : Fact (2 ≤ n)] :
    NaryEllipticRing n (NEll n R) where
  op := opFun n
  two_le := hn.out
  eg1 σ a := by
    apply ext
    change 1 - ∑ i : Fin n, (a (σ i)).val = 1 - ∑ i : Fin n, (a i).val
    congr 1
    exact Fintype.sum_equiv σ _ _ fun i ↦ rfl
  eg2 a s := by
    apply ext
    dsimp only [opFun]
    rw [sum_consN_val (Nat.le_of_succ_le hn.out) _ a,
      sum_consN_val (Nat.le_of_succ_le hn.out) s a]
    ring
  eg3 x y w z := by
    apply ext
    dsimp only [opFun]
    have hn1 : 1 ≤ n := Nat.le_of_succ_le hn.out
    rw [sum_snocN_val hn1 x _, sum_snocN_val hn1 y _, sum_consN_val hn1 z w,
      sum_snocN_val hn1 w _, sum_snocN_val hn1 y _, sum_consN_val hn1 z x]
    ring
  circ := circFun n
  one := ⟨0⟩
  circ_assoc a b c := by apply ext; dsimp only [circFun]; ring
  one_circ a := by apply ext; dsimp only [circFun]; ring
  circ_comm a b := by apply ext; dsimp only [circFun]; ring
  distrib_right a b := by
    apply ext
    dsimp only [opFun, circFun]
    have hsum : ∑ i : Fin n, ((a i).val + b.val - ((n + 1 : ℕ) : R) * (a i).val * b.val) =
        (∑ i : Fin n, (a i).val) + (n : R) * b.val -
          ((n + 1 : ℕ) : R) * (∑ i : Fin n, (a i).val) * b.val := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum]
    push_cast
    ring

@[simp]
theorem val_op {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (a : Fin n → NEll n R) :
    (op a).val = 1 - ∑ i : Fin n, (a i).val :=
  rfl

@[simp]
theorem val_one {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] :
    (NaryEllipticRing.one n : NEll n R).val = 0 :=
  rfl

@[simp]
theorem val_circ {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (a b : NEll n R) :
    (NaryEllipticRing.circ n a b).val =
      a.val + b.val - ((n + 1 : ℕ) : R) * a.val * b.val :=
  rfl

/-- Functorial action of a ring homomorphism `f : R →+* S` on standard `n`-ary elliptic rings
`NEll n R → NEll n S`. -/
def map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Fact (2 ≤ n)] (f : R →+* S) :
    NaryEllipticRingHom n (NEll n R) (NEll n S) where
  toFun x := ⟨f x.val⟩
  map_op' a := by
    apply ext
    rw [val_op, val_op]
    simp [map_sub, map_one, map_sum]
  map_one' := by
    apply ext
    rw [val_one, val_one]
    exact map_zero f
  map_circ' x y := by
    apply ext
    rw [val_circ, val_circ]
    simp [map_sub, map_add, map_mul, map_natCast]

@[simp]
theorem map_apply {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Fact (2 ≤ n)] (f : R →+* S)
    (x : NEll n R) : (map f x).val = f x.val :=
  rfl

@[simp]
theorem map_id {n : ℕ} (R : Type*) [CommRing R] [Fact (2 ≤ n)] :
    map (n := n) (RingHom.id R) = NaryEllipticRingHom.id (NEll n R) := by
  ext x; rfl

theorem map_comp {n : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Fact (2 ≤ n)]
    (g : S →+* T) (f : R →+* S) :
    map (n := n) (g.comp f) = (map g).comp (map f) := by
  ext x; rfl

/-- Functorial equivalence of standard `n`-ary elliptic rings induced by a ring isomorphism
`R ≃+* S`. -/
def mapEquiv {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Fact (2 ≤ n)] (e : R ≃+* S) :
    NaryEllipticRingEquiv n (NEll n R) (NEll n S) where
  toFun x := ⟨e x.val⟩
  invFun y := ⟨e.symm y.val⟩
  left_inv x := by apply ext; simp
  right_inv y := by apply ext; simp
  map_op' := (map (n := n) (e : R →+* S)).map_op'
  map_one' := (map (n := n) (e : R →+* S)).map_one'
  map_circ' := (map (n := n) (e : R →+* S)).map_circ'

@[simp]
theorem mapEquiv_apply {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Fact (2 ≤ n)]
    (e : R ≃+* S) (x : NEll n R) : (mapEquiv (n := n) e x).val = e x.val :=
  rfl

/-! ### Parametric Operations `ast_r` and `circ_λ` -/

/-- Type wrapper for the parametric `(r, lam)` `n`-ary elliptic ring over `R` satisfying
`lam * r = n + 1`. -/
structure ParamNEll (n : ℕ) {R : Type*} (r lam : R) where
  /-- The underlying element of `R`. -/
  val : R
  deriving DecidableEq

namespace ParamNEll

@[ext]
theorem ext {n : ℕ} {R : Type*} {r lam : R} {a b : ParamNEll n r lam} (h : a.val = b.val) :
    a = b := by
  cases a; cases b; congr

/-- The parametric `n`-ary elliptic operation `a₁ * ... * aₙ := r - ∑ i, a i`. -/
def opFun {n : ℕ} {R : Type*} [CommRing R] {r lam : R}
    (a : Fin n → ParamNEll n r lam) : ParamNEll n r lam :=
  ⟨r - ∑ i : Fin n, (a i).val⟩

/-- The parametric `∘_λ` multiplication `a ∘_λ b := a + b - λ * a * b`. -/
def circFun {n : ℕ} {R : Type*} [CommRing R] {r lam : R}
    (a b : ParamNEll n r lam) : ParamNEll n r lam :=
  ⟨a.val + b.val - lam * a.val * b.val⟩

private theorem sum_consN_val {n : ℕ} {R : Type*} [CommRing R] {r lam : R} (hn : 1 ≤ n)
    (s : ParamNEll n r lam) (a : Fin (n - 1) → ParamNEll n r lam) :
    (∑ i : Fin n, (consN hn s a i).val) = s.val + ∑ j : Fin (n - 1), (a j).val := by
  have h := sum_consN hn s.val (fun j ↦ (a j).val)
  have hcomp : (fun i ↦ (consN hn s a i).val) = consN hn s.val (fun j ↦ (a j).val) :=
    comp_consN ParamNEll.val hn s a
  calc
    (∑ i : Fin n, (consN hn s a i).val)
      = ∑ i : Fin n, consN hn s.val (fun j ↦ (a j).val) i := by simp only [hcomp]
    _ = s.val + ∑ j : Fin (n - 1), (a j).val := h

private theorem sum_snocN_val {n : ℕ} {R : Type*} [CommRing R] {r lam : R} (hn : 1 ≤ n)
    (a : Fin (n - 1) → ParamNEll n r lam) (s : ParamNEll n r lam) :
    (∑ i : Fin n, (snocN hn a s i).val) = (∑ j : Fin (n - 1), (a j).val) + s.val := by
  have h := sum_snocN hn (fun j ↦ (a j).val) s.val
  have hcomp : (fun i ↦ (snocN hn a s i).val) = snocN hn (fun j ↦ (a j).val) s.val :=
    comp_snocN ParamNEll.val hn a s
  calc
    (∑ i : Fin n, (snocN hn a s i).val)
      = ∑ i : Fin n, snocN hn (fun j ↦ (a j).val) s.val i := by simp only [hcomp]
    _ = (∑ j : Fin (n - 1), (a j).val) + s.val := h

/-- Exact distributivity criterion for parametric operations: `(opFun a) ∘_λ b = opFun (a · ∘_λ b)`
holds for all `a, b` iff `lam * r = n + 1`. -/
theorem distrib_right_iff {n : ℕ} {R : Type*} [CommRing R] (r lam : R) :
    (∀ (a : Fin n → ParamNEll n r lam) (b : ParamNEll n r lam),
      circFun (opFun a) b = opFun (fun i ↦ circFun (a i) b)) ↔
      lam * r = ((n + 1 : ℕ) : R) := by
  constructor
  · intro hdistrib
    have h0 := congrArg ParamNEll.val (hdistrib (fun _ ↦ ⟨0⟩) ⟨1⟩)
    simp only [opFun, circFun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      sub_zero, mul_one, zero_add, mul_zero, nsmul_eq_mul] at h0
    calc
      lam * r = (r + 1) - (r + 1 - lam * r) := by ring
      _ = (r + 1) - (r - (n : R)) := by rw [h0]
      _ = ((n + 1 : ℕ) : R) := by push_cast; ring
  · intro h a b
    apply ext
    dsimp only [opFun, circFun]
    have hsum : ∑ i : Fin n, ((a i).val + b.val - lam * (a i).val * b.val) =
        (∑ i : Fin n, (a i).val) + (n : R) * b.val -
          lam * (∑ i : Fin n, (a i).val) * b.val := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsum]
    calc
      r - (∑ i, (a i).val) + b.val - lam * (r - ∑ i, (a i).val) * b.val
        = r - ∑ i, (a i).val + b.val * (1 - lam * r + lam * ∑ i, (a i).val) := by ring
      _ = r - ∑ i, (a i).val +
            b.val * (1 - ((n + 1 : ℕ) : R) + lam * ∑ i, (a i).val) := by rw [h]
      _ = r - ((∑ i, (a i).val) + ↑n * b.val - lam * (∑ i, (a i).val) * b.val) := by
            push_cast; ring

/-- Parametric `(r, λ)` `n`-ary elliptic ring structure when `λ * r = n + 1`. -/
@[instance_reducible]
def instNaryEllipticRing (n : ℕ) {R : Type*} [CommRing R] [hn : Fact (2 ≤ n)]
    (r lam : R) (h : lam * r = ((n + 1 : ℕ) : R)) :
    NaryEllipticRing n (ParamNEll n r lam) where
  op := opFun
  two_le := hn.out
  eg1 σ a := by
    apply ext; dsimp only [opFun]; congr 1
    exact Fintype.sum_equiv σ _ _ fun i ↦ rfl
  eg2 a s := by
    apply ext; dsimp only [opFun]
    have hn1 : 1 ≤ n := Nat.le_of_succ_le hn.out
    rw [sum_consN_val hn1 _ a, sum_consN_val hn1 s a]
    ring
  eg3 x y w z := by
    apply ext; dsimp only [opFun]
    have hn1 : 1 ≤ n := Nat.le_of_succ_le hn.out
    rw [sum_snocN_val hn1 x _, sum_snocN_val hn1 y _, sum_consN_val hn1 z w,
      sum_snocN_val hn1 w _, sum_snocN_val hn1 y _, sum_consN_val hn1 z x]
    ring
  circ := circFun
  one := ⟨0⟩
  circ_assoc a b c := by apply ext; dsimp only [circFun]; ring
  one_circ a := by apply ext; dsimp only [circFun]; ring
  circ_comm a b := by apply ext; dsimp only [circFun]; ring
  distrib_right := (distrib_right_iff r lam).mpr h

end ParamNEll

/-- When `r ∈ Rˣ` and `λ = (n + 1) * r⁻¹`, `a ↦ r * a` is an isomorphism
`NEll n R ≃ ParamNEll n r λ`. -/
def equivOfUnit {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (r : Rˣ) :
    let _ := ParamNEll.instNaryEllipticRing n (r : R) (((n + 1 : ℕ) : R) * (r⁻¹ : Rˣ))
      (by rw [mul_assoc, Units.inv_mul, mul_one])
    NaryEllipticRingEquiv n (NEll n R)
      (ParamNEll n (r : R) (((n + 1 : ℕ) : R) * (r⁻¹ : Rˣ))) :=
  let _ := ParamNEll.instNaryEllipticRing n (r : R) (((n + 1 : ℕ) : R) * (r⁻¹ : Rˣ))
    (by rw [mul_assoc, Units.inv_mul, mul_one])
  { toFun := fun a ↦ ⟨(r : R) * a.val⟩
    invFun := fun a ↦ ⟨(r⁻¹ : Rˣ) * a.val⟩
    left_inv := fun a ↦ by
      apply ext; dsimp only
      rw [← mul_assoc, Units.inv_mul, one_mul]
    right_inv := fun a ↦ by
      apply ParamNEll.ext; dsimp only
      rw [← mul_assoc, Units.mul_inv, one_mul]
    map_op' := fun a ↦ by
      apply ParamNEll.ext
      change (r : R) * (1 - ∑ i : Fin n, (a i).val) =
        (r : R) - ∑ i : Fin n, (r : R) * (a i).val
      rw [mul_sub, mul_one, Finset.mul_sum]
    map_one' := by
      apply ParamNEll.ext
      change (r : R) * 0 = 0
      ring
    map_circ' := fun x y ↦ by
      apply ParamNEll.ext
      change (r : R) * (x.val + y.val - ((n + 1 : ℕ) : R) * x.val * y.val) =
        (r : R) * x.val + (r : R) * y.val -
          (((n + 1 : ℕ) : R) * ((r⁻¹ : Rˣ) : R)) * ((r : R) * x.val) * ((r : R) * y.val)
      have hmul : (((r⁻¹ : Rˣ) : R) * (r : R)) = 1 := Units.inv_mul r
      calc
        (r : R) * (x.val + y.val - ((n + 1 : ℕ) : R) * x.val * y.val)
          = (r : R) * x.val + (r : R) * y.val -
              ((n + 1 : ℕ) : R) * 1 * (r : R) * x.val * y.val := by ring
        _ = (r : R) * x.val + (r : R) * y.val -
              ((n + 1 : ℕ) : R) * (((r⁻¹ : Rˣ) : R) * (r : R)) * (r : R) * x.val * y.val := by
            rw [hmul]
        _ = (r : R) * x.val + (r : R) * y.val -
              (((n + 1 : ℕ) : R) * ((r⁻¹ : Rˣ) : R)) * ((r : R) * x.val) * ((r : R) * y.val) := by
            ring }

/-- The dual `n`-ary elliptic ring on `R` with `r = n + 1` and `λ = 1`. -/
@[instance_reducible]
def dualNaryEllipticRing (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)] :
    NaryEllipticRing n (ParamNEll n ((n + 1 : ℕ) : R) 1) :=
  ParamNEll.instNaryEllipticRing n ((n + 1 : ℕ) : R) 1 (one_mul _)

/-! ### The Norm Map `Σₙ` -/

/-- The norm map `Σₙ : NEll n R → R` defined by `Σₙ(a) := 1 - (n + 1) * a`. -/
def sigmaVal (n : ℕ) {R : Type*} [CommRing R] (a : NEll n R) : R :=
  1 - ((n + 1 : ℕ) : R) * a.val

@[simp]
theorem sigmaVal_zero (n : ℕ) {R : Type*} [CommRing R] :
    sigmaVal n (⟨0⟩ : NEll n R) = 1 := by
  simp [sigmaVal]

theorem sigmaVal_one (n : ℕ) {R : Type*} [CommRing R] :
    sigmaVal n (⟨1⟩ : NEll n R) = -(n : R) := by
  simp only [sigmaVal]; push_cast; ring

theorem sigmaVal_circ (n : ℕ) {R : Type*} [CommRing R] (a b : NEll n R) :
    sigmaVal n (circFun n a b) = sigmaVal n a * sigmaVal n b := by
  simp only [sigmaVal, circFun]
  ring

/-- The norm map `Σₙ : NEll n R →* R` is a monoid homomorphism from
`(NEll n R, ∘ₙ, 0)` to `(R, ·, 1)`. -/
def sigmaHom (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)] :
    @MonoidHom (NEll n R) R
      (@Monoid.toMulOneClass (NEll n R)
        (@CommMonoid.toMonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)))).toMulOne
      (@Monoid.toMulOneClass R (@CommMonoid.toMonoid R CommRing.toCommMonoid)).toMulOne :=
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  { toFun := sigmaVal n
    map_one' := sigmaVal_zero n
    map_mul' := sigmaVal_circ n }

@[simp]
theorem sigmaHom_apply {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (a : NEll n R) :
    (sigmaHom n R) a = sigmaVal n a :=
  rfl

/-- Sum identity `Σₙ(a) + Σₙ(1 - a) = 1 - n`. -/
theorem sigmaVal_add_sigmaVal_one_sub (n : ℕ) {R : Type*} [CommRing R] (a : NEll n R) :
    sigmaVal n a + sigmaVal n ⟨1 - a.val⟩ = 1 - (n : R) := by
  simp only [sigmaVal]
  push_cast
  ring

/-! ### Injectivity of `Σₙ`, Degenerate `n + 1 = 0`, and `z = 1 / (n + 1)` -/

/-- When `n + 1` is regular (`IsSMulRegular R (n + 1)`),
the norm map `Σₙ : NEll n R → R` is injective, with range
`{ m : R | ∃ t : R, m = 1 + (n + 1) * t }`. -/
theorem sigmaVal_injective {n : ℕ} {R : Type*} [CommRing R]
    (hreg : IsSMulRegular R (n + 1)) : Function.Injective (sigmaVal n (R := R)) := by
  intro a b hab
  apply ext
  have h1 : ((n + 1 : ℕ) : R) * a.val = ((n + 1 : ℕ) : R) * b.val := by
    have h0 : (1 - ((n + 1 : ℕ) : R) * a.val) - (1 - ((n + 1 : ℕ) : R) * b.val) = 0 :=
      sub_eq_zero.mpr hab
    calc
      ((n + 1 : ℕ) : R) * a.val
        = ((n + 1 : ℕ) : R) * b.val -
            ((1 - ((n + 1 : ℕ) : R) * a.val) - (1 - ((n + 1 : ℕ) : R) * b.val)) := by ring
      _ = ((n + 1 : ℕ) : R) * b.val - 0 := by rw [h0]
      _ = ((n + 1 : ℕ) : R) * b.val := sub_zero _
  have h2 : (n + 1) • a.val = (n + 1) • b.val := by
    simpa only [nsmul_eq_mul] using h1
  exact hreg h2

theorem range_sigmaVal (n : ℕ) (R : Type*) [CommRing R] :
    Set.range (sigmaVal n (R := R)) =
      { m : R | ∃ t : R, m = 1 + ((n + 1 : ℕ) : R) * t } := by
  ext m
  constructor
  · rintro ⟨⟨a⟩, rfl⟩
    exact ⟨-a, by simp [sigmaVal, mul_neg, sub_eq_add_neg]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨-t⟩, by simp [sigmaVal, mul_neg, sub_eq_add_neg]⟩

/-- When `(n + 1 : R) = 0`, `∘ₙ` agrees with `+` on `R`, and every element is a
`∘ₙ`-unit. -/
theorem circ_eq_add_of_natCast_eq_zero {n : ℕ} {R : Type*} [CommRing R]
    (h0 : ((n + 1 : ℕ) : R) = 0) (a b : NEll n R) :
    circFun n a b = ⟨a.val + b.val⟩ := by
  simp [circFun, h0]

theorem isCircUnit_of_natCast_eq_zero {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (h0 : ((n + 1 : ℕ) : R) = 0) (a : NEll n R) :
    IsCircUnit n a := by
  refine ⟨⟨-a.val⟩, ?_⟩
  apply ext
  rw [val_circ, val_one, h0]
  ring

/-- When `(n + 1 : R) = 0`, `(NEll n R, ∘ₙ, 0)` is isomorphic as a commutative monoid to
`(Multiplicative R, *, 1)` (corresponding to `(R, +, 0)`). -/
def mulEquivMultiplicativeOfNatCastEqZero {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (h0 : ((n + 1 : ℕ) : R) = 0) :
    let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
    NEll n R ≃* Multiplicative R :=
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  { toFun := fun a ↦ Multiplicative.ofAdd a.val
    invFun := fun x ↦ ⟨Multiplicative.toAdd x⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun a b ↦ by
      change Multiplicative.ofAdd (circFun n a b).val =
        Multiplicative.ofAdd a.val * Multiplicative.ofAdd b.val
      rw [circ_eq_add_of_natCast_eq_zero h0 a b]
      rfl }

@[simp]
theorem mulEquivMultiplicativeOfNatCastEqZero_apply {n : ℕ} {R : Type*} [CommRing R]
    [Fact (2 ≤ n)] (h0 : ((n + 1 : ℕ) : R) = 0) (a : NEll n R) :
    mulEquivMultiplicativeOfNatCastEqZero h0 a = Multiplicative.ofAdd a.val :=
  rfl

/-- When `n + 1` is a unit in `R` with inverse `z = 1 / (n + 1)`:
(i) `z` is an absorbing element (`a ∘ₙ z = z`);
(ii) `z *ₙ ... *ₙ z = z`;
(iii) `Σₙ(z) = 0`. -/
theorem inv_natCast_isAbsorbing {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    {z : R} (hz : ((n + 1 : ℕ) : R) * z = 1) :
    IsAbsorbing n (⟨z⟩ : NEll n R) := by
  intro a
  apply ext
  rw [val_circ]
  calc
    z + a.val - ((n + 1 : ℕ) : R) * z * a.val = z + a.val - 1 * a.val := by rw [hz]
    _ = z := by ring

theorem inv_natCast_op_const {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    {z : R} (hz : ((n + 1 : ℕ) : R) * z = 1) :
    op (fun _ : Fin n ↦ (⟨z⟩ : NEll n R)) = ⟨z⟩ := by
  apply ext
  rw [val_op]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hz' : (n : R) * z + z = 1 := by
    calc
      (n : R) * z + z = ((n + 1 : ℕ) : R) * z := by push_cast; ring
      _ = 1 := hz
  calc
    1 - (n : R) * z = ((n : R) * z + z) - (n : R) * z := by rw [hz']
    _ = z := by ring

theorem inv_natCast_sigmaVal {n : ℕ} {R : Type*} [CommRing R]
    {z : R} (hz : ((n + 1 : ℕ) : R) * z = 1) :
    sigmaVal n (⟨z⟩ : NEll n R) = 0 := by
  simp only [sigmaVal, hz, sub_self]

/-! ### Product Isomorphism and Localization -/

/-- Product `n`-ary elliptic ring structure on `A × B`. -/
@[instance_reducible]
def prodNaryEllipticRing (n : ℕ) (A B : Type*) [NaryEllipticRing n A] [NaryEllipticRing n B] :
    NaryEllipticRing n (A × B) where
  op a := (op (fun i ↦ (a i).1), op (fun i ↦ (a i).2))
  two_le := two_le A
  eg1 σ a := by
    apply Prod.ext
    · exact eg1 σ (fun i ↦ (a i).1)
    · exact eg1 σ (fun i ↦ (a i).2)
  eg2 a s := by
    apply Prod.ext
    · change op (fun i ↦ (consN (one_le A) (op (fun j ↦ (consN (one_le A) s a j).1),
          op (fun j ↦ (consN (one_le A) s a j).2)) a i).1) = s.1
      have h1 : (fun i ↦ (consN (one_le A) (op (fun j ↦ (consN (one_le A) s a j).1),
            op (fun j ↦ (consN (one_le A) s a j).2)) a i).1) =
          consN (one_le A) (op (consN (one_le A) s.1 (fun j ↦ (a j).1)))
            (fun j ↦ (a j).1) := by
        have hcomp1 : (fun i ↦ (consN (one_le A) s a i).1) =
            consN (one_le A) s.1 (fun j ↦ (a j).1) := comp_consN Prod.fst (one_le A) s a
        have hcomp2 : (fun i ↦ (consN (one_le A) (op (fun j ↦ (consN (one_le A) s a j).1),
              op (fun j ↦ (consN (one_le A) s a j).2)) a i).1) =
            consN (one_le A) (op (fun j ↦ (consN (one_le A) s a j).1))
              (fun j ↦ (a j).1) := comp_consN Prod.fst (one_le A) _ a
        rw [hcomp2, hcomp1]
      rw [h1]
      exact eg2 (fun j ↦ (a j).1) s.1
    · change op (fun i ↦ (consN (one_le A) (op (fun j ↦ (consN (one_le A) s a j).1),
          op (fun j ↦ (consN (one_le A) s a j).2)) a i).2) = s.2
      have h2 : (fun i ↦ (consN (one_le A) (op (fun j ↦ (consN (one_le A) s a j).1),
            op (fun j ↦ (consN (one_le A) s a j).2)) a i).2) =
          consN (one_le A) (op (consN (one_le A) s.2 (fun j ↦ (a j).2)))
            (fun j ↦ (a j).2) := by
        have hcomp1 : (fun i ↦ (consN (one_le A) s a i).2) =
            consN (one_le A) s.2 (fun j ↦ (a j).2) := comp_consN Prod.snd (one_le A) s a
        have hcomp2 : (fun i ↦ (consN (one_le A) (op (fun j ↦ (consN (one_le A) s a j).1),
              op (fun j ↦ (consN (one_le A) s a j).2)) a i).2) =
            consN (one_le A) (op (fun j ↦ (consN (one_le A) s a j).2))
              (fun j ↦ (a j).2) := comp_consN Prod.snd (one_le A) _ a
        rw [hcomp2, hcomp1]
      rw [h2]
      exact eg2 (fun j ↦ (a j).2) s.2
  eg3 x y w z := by
    apply Prod.ext
    · have hcw1 : (fun k ↦ (consN (one_le A) z w k).1) =
          consN (one_le A) z.1 (fun k ↦ (w k).1) := comp_consN Prod.fst (one_le A) z w
      have hcx1 : (fun k ↦ (consN (one_le A) z x k).1) =
          consN (one_le A) z.1 (fun k ↦ (x k).1) := comp_consN Prod.fst (one_le A) z x
      have hs1_fn (u : Fin (n - 1) → A × B) (t : A × B) :
          (fun j ↦ (snocN (one_le A) u t j).1) =
            snocN (one_le A) (fun j ↦ (u j).1) t.1 := comp_snocN Prod.fst (one_le A) u t
      change op (fun i ↦ (snocN (one_le A) x (op (fun j ↦ (snocN (one_le A) y
            (op (fun k ↦ (consN (one_le A) z w k).1),
              op (fun k ↦ (consN (one_le A) z w k).2)) j).1),
            op (fun j ↦ (snocN (one_le A) y (op (fun k ↦ (consN (one_le A) z w k).1),
              op (fun k ↦ (consN (one_le A) z w k).2)) j).2)) i).1) =
          op (fun i ↦ (snocN (one_le A) w (op (fun j ↦ (snocN (one_le A) y
            (op (fun k ↦ (consN (one_le A) z x k).1),
              op (fun k ↦ (consN (one_le A) z x k).2)) j).1),
            op (fun j ↦ (snocN (one_le A) y (op (fun k ↦ (consN (one_le A) z x k).1),
              op (fun k ↦ (consN (one_le A) z x k).2)) j).2)) i).1)
      simp only [hs1_fn, hcw1, hcx1]
      exact eg3 (fun i ↦ (x i).1) (fun i ↦ (y i).1) (fun i ↦ (w i).1) z.1
    · have hcw2 : (fun k ↦ (consN (one_le A) z w k).2) =
          consN (one_le A) z.2 (fun k ↦ (w k).2) := comp_consN Prod.snd (one_le A) z w
      have hcx2 : (fun k ↦ (consN (one_le A) z x k).2) =
          consN (one_le A) z.2 (fun k ↦ (x k).2) := comp_consN Prod.snd (one_le A) z x
      have hs2_fn (u : Fin (n - 1) → A × B) (t : A × B) :
          (fun j ↦ (snocN (one_le A) u t j).2) =
            snocN (one_le A) (fun j ↦ (u j).2) t.2 := comp_snocN Prod.snd (one_le A) u t
      change op (fun i ↦ (snocN (one_le A) x (op (fun j ↦ (snocN (one_le A) y
            (op (fun k ↦ (consN (one_le A) z w k).1),
              op (fun k ↦ (consN (one_le A) z w k).2)) j).1),
            op (fun j ↦ (snocN (one_le A) y (op (fun k ↦ (consN (one_le A) z w k).1),
              op (fun k ↦ (consN (one_le A) z w k).2)) j).2)) i).2) =
          op (fun i ↦ (snocN (one_le A) w (op (fun j ↦ (snocN (one_le A) y
            (op (fun k ↦ (consN (one_le A) z x k).1),
              op (fun k ↦ (consN (one_le A) z x k).2)) j).1),
            op (fun j ↦ (snocN (one_le A) y (op (fun k ↦ (consN (one_le A) z x k).1),
              op (fun k ↦ (consN (one_le A) z x k).2)) j).2)) i).2)
      simp only [hs2_fn, hcw2, hcx2]
      exact eg3 (fun i ↦ (x i).2) (fun i ↦ (y i).2) (fun i ↦ (w i).2) z.2
  circ x y := (NaryEllipticRing.circ n x.1 y.1, NaryEllipticRing.circ n x.2 y.2)
  one := (NaryEllipticRing.one n, NaryEllipticRing.one n)
  circ_assoc a b c := Prod.ext (circ_assoc _ _ _) (circ_assoc _ _ _)
  one_circ a := Prod.ext (one_circ _) (one_circ _)
  circ_comm a b := Prod.ext (circ_comm _ _) (circ_comm _ _)
  distrib_right a b := Prod.ext (distrib_right _ _) (distrib_right _ _)

/-- Natural isomorphism `NEll n (R × S) ≃ NEll n R × NEll n S`. -/
def prodEquiv (n : ℕ) (R S : Type*) [CommRing R] [CommRing S] [Fact (2 ≤ n)] :
    let _ := prodNaryEllipticRing n (NEll n R) (NEll n S)
    NaryEllipticRingEquiv n (NEll n (R × S)) (NEll n R × NEll n S) :=
  let _ := prodNaryEllipticRing n (NEll n R) (NEll n S)
  { toFun := fun x ↦ (⟨x.val.1⟩, ⟨x.val.2⟩)
    invFun := fun p ↦ ⟨(p.1.val, p.2.val)⟩
    left_inv := fun ⟨⟨_, _⟩⟩ ↦ rfl
    right_inv := fun ⟨⟨_⟩, ⟨_⟩⟩ ↦ rfl
    map_op' := fun a ↦ by
      apply Prod.ext
      · apply ext
        change 1 - (∑ c : Fin n, (a c).val).1 = 1 - ∑ c : Fin n, (a c).val.1
        simp [Prod.fst_sum]
      · apply ext
        change 1 - (∑ c : Fin n, (a c).val).2 = 1 - ∑ c : Fin n, (a c).val.2
        simp [Prod.snd_sum]
    map_one' := Prod.ext (ext rfl) (ext rfl)
    map_circ' := fun x y ↦ Prod.ext (ext rfl) (ext rfl) }

@[simp]
theorem prodEquiv_apply {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Fact (2 ≤ n)]
    (x : NEll n (R × S)) : prodEquiv n R S x = (⟨x.val.1⟩, ⟨x.val.2⟩) :=
  rfl

@[simp]
theorem prodEquiv_symm_apply {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Fact (2 ≤ n)]
    (p : NEll n R × NEll n S) :
    (let _ := prodNaryEllipticRing n (NEll n R) (NEll n S)
     (prodEquiv n R S).symm p) = ⟨(p.1.val, p.2.val)⟩ :=
  rfl

/-- Characterization of `∘ₙ`-units in `NEll n (Localization S)`:
an element `a : NEll n (Localization S)` is a `∘ₙ`-unit iff `Σₙ(a)` is a unit in
`Localization S`. -/
theorem localization_unit_iff {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (S : Submonoid R)
    (a : NEll n (Localization S)) :
    IsCircUnit n a ↔ IsUnit (sigmaVal n a) := by
  constructor
  · rintro ⟨b, hb⟩
    have h1 := congrArg (sigmaVal n) hb
    change sigmaVal n (circFun n a b) = sigmaVal n ⟨0⟩ at h1
    rw [sigmaVal_circ, sigmaVal_zero] at h1
    exact isUnit_iff_exists_inv.mpr ⟨sigmaVal n b, h1⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨-a.val * (u⁻¹ : (Localization S)ˣ)⟩, ?_⟩
    apply ext
    rw [val_circ, val_one]
    have hsig : ((n + 1 : ℕ) : Localization S) * a.val = 1 - (u : Localization S) := by
      have h0 : sigmaVal n a = (u : Localization S) := hu.symm
      simp only [sigmaVal] at h0
      calc
        ((n + 1 : ℕ) : Localization S) * a.val
          = 1 - (1 - ((n + 1 : ℕ) : Localization S) * a.val) := by ring
        _ = 1 - (u : Localization S) := by rw [h0]
    calc
      a.val + (-a.val * (u⁻¹ : (Localization S)ˣ)) -
          ((n + 1 : ℕ) : Localization S) * a.val * (-a.val * (u⁻¹ : (Localization S)ˣ))
        = a.val - a.val * (u⁻¹ : (Localization S)ˣ) *
            (1 - ((n + 1 : ℕ) : Localization S) * a.val) := by ring
      _ = a.val - a.val * (u⁻¹ : (Localization S)ˣ) *
            (1 - (1 - (u : Localization S))) := by rw [hsig]
      _ = a.val - a.val * ((u⁻¹ : (Localization S)ˣ) * (u : Localization S)) := by ring
      _ = a.val - a.val * 1 := by rw [Units.inv_mul]
      _ = 0 := by ring

section LocalizationNEll

private theorem circFun_val_sub_circFun_val {n : ℕ} {R : Type*} [CommRing R]
    (c x y : NEll n R) :
    (circFun n c x).val - (circFun n c y).val = sigmaVal n c * (x.val - y.val) := by
  simp only [circFun, sigmaVal]; ring

private theorem sigmaVal_mul_sub_sigmaVal_mul {n : ℕ} {R : Type*} [CommRing R]
    (a₁ a₂ u₁ u₂ : NEll n R) :
    sigmaVal n u₂ * (a₁.val - u₁.val) - sigmaVal n u₁ * (a₂.val - u₂.val) =
      (circFun n u₂ a₁).val - (circFun n u₁ a₂).val := by
  simp only [circFun, sigmaVal]; ring

private theorem circFun_val_sub_circFun_val_prod {n : ℕ} {R : Type*} [CommRing R]
    (a₁ a₂ u₁ u₂ : NEll n R) :
    sigmaVal n u₂ * (a₁.val - u₁.val) + sigmaVal n u₁ * (a₂.val - u₂.val) -
        ((n + 1 : ℕ) : R) * (a₁.val - u₁.val) * (a₂.val - u₂.val) =
      (circFun n a₁ a₂).val - (circFun n u₁ u₂).val := by
  simp only [circFun, sigmaVal]; ring

/-- Exact localization-relation identity bridging `(NEll n R, ∘ₙ, 0)`-localization and
`R`-localization at `U.map (sigmaHom n R)`. -/
theorem loc_rel_identity {n : ℕ} {R : Type*} [CommRing R] (c a₁ a₂ u₁ u₂ : NEll n R) :
    (circFun n c (circFun n u₂ a₁)).val - (circFun n c (circFun n u₁ a₂)).val =
      sigmaVal n c * (sigmaVal n u₂ * (a₁.val - u₁.val) - sigmaVal n u₁ * (a₂.val - u₂.val)) := by
  rw [circFun_val_sub_circFun_val, sigmaVal_mul_sub_sigmaVal_mul]

/-- Norm image `U.map (sigmaHom n R)` of a `∘ₙ`-submonoid `U` of `NEll n R`. -/
abbrev sigmaImageSubmonoid (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass) :
    Submonoid R :=
  let _ := (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass
  Submonoid.map (sigmaHom n R) U

/-- Canonical map from the monoid localization `@Localization (NEll n R) _ U` to
`NEll n (Localization (sigmaImageSubmonoid n R U))`, sending `a /ₙ u` to `(a - u) / Σₙ(u)`. -/
def locToNEllFun (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass) :
    @Localization (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)) U →
      NEll n (Localization (sigmaImageSubmonoid n R U)) :=
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  fun q ↦ Localization.liftOn q
    (fun a u ↦ ⟨Localization.mk (a.val - u.1.val)
      (⟨sigmaVal n u.1, u.1, u.2, rfl⟩ : sigmaImageSubmonoid n R U)⟩)
    (fun {a₁ a₂ u₁ u₂} h ↦ by
      rcases (@Localization.r_iff_exists (NEll n R) _ U (a₁, u₁) (a₂, u₂)).mp h with ⟨c, hc⟩
      have hdiff : (circFun n c.1 (circFun n u₂.1 a₁)).val -
          (circFun n c.1 (circFun n u₁.1 a₂)).val = 0 :=
        sub_eq_zero.mpr (congrArg NEll.val hc)
      rw [loc_rel_identity, mul_sub, sub_eq_zero] at hdiff
      apply ext
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨(⟨sigmaVal n c.1, c.1, c.2, rfl⟩ : sigmaImageSubmonoid n R U), hdiff⟩)

theorem locToNEllFun_mk (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass)
    (a : NEll n R) (u : U) :
    locToNEllFun n R U (@Localization.mk (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R))
      U a u) = ⟨Localization.mk (a.val - u.1.val)
        (⟨sigmaVal n u.1, u.1, u.2, rfl⟩ : sigmaImageSubmonoid n R U)⟩ := by
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  dsimp only [locToNEllFun]
  exact Localization.liftOn_mk _ _ a u

theorem locToNEllFun_bijective (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass) :
    Function.Bijective (locToNEllFun n R U) := by
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  constructor
  · intro q₁ q₂ hq
    induction q₁ using Localization.induction_on with | H x₁ =>
    induction q₂ using Localization.induction_on with | H x₂ =>
    rcases x₁ with ⟨a₁, u₁⟩
    rcases x₂ with ⟨a₂, u₂⟩
    rw [locToNEllFun_mk, locToNEllFun_mk] at hq
    have hval := congrArg NEll.val hq
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    rcases hval with ⟨⟨s, c, hc, rfl⟩, hs⟩
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨⟨c, hc⟩, ?_⟩
    apply ext
    change (circFun n c (circFun n u₂.1 a₁)).val = (circFun n c (circFun n u₁.1 a₂)).val
    rw [← sub_eq_zero, loc_rel_identity, mul_sub, sub_eq_zero]
    exact hs
  · rintro ⟨y⟩
    induction y using Localization.induction_on with | H x =>
    rcases x with ⟨r, ⟨s, u, hu, rfl⟩⟩
    refine ⟨Localization.mk ⟨r + u.val⟩ ⟨u, hu⟩, ?_⟩
    rw [locToNEllFun_mk]
    apply ext
    change Localization.mk (r + u.val - u.val)
        (⟨sigmaVal n u, u, hu, rfl⟩ : sigmaImageSubmonoid n R U) =
      Localization.mk r (⟨sigmaVal n u, u, hu, rfl⟩ : sigmaImageSubmonoid n R U)
    simp

/-- Bijection between `@Localization (NEll n R) _ U` and
`NEll n (Localization (sigmaImageSubmonoid n R U))`. -/
noncomputable def locEquiv (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass) :
    @Localization (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)) U ≃
      NEll n (Localization (sigmaImageSubmonoid n R U)) :=
  Equiv.ofBijective (locToNEllFun n R U) (locToNEllFun_bijective n R U)

theorem locEquiv_mk (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass)
    (a : NEll n R) (u : U) :
    locEquiv n R U (@Localization.mk (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R))
      U a u) = ⟨Localization.mk (a.val - u.1.val)
        (⟨sigmaVal n u.1, u.1, u.2, rfl⟩ : sigmaImageSubmonoid n R U)⟩ :=
  locToNEllFun_mk n R U a u

theorem locEquiv_one (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass) :
    locEquiv n R U (1 : @Localization (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)) U) =
      NaryEllipticRing.one n := by
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  rw [← @Localization.mk_one (NEll n R) _ U, locEquiv_mk]
  apply ext
  simp [Localization.mk_zero]

theorem locEquiv_mul (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass)
    (x y : @Localization (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)) U) :
    let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
    locEquiv n R U (x * y) = NaryEllipticRing.circ n (locEquiv n R U x) (locEquiv n R U y) := by
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  induction x using Localization.induction_on with | H x' =>
  induction y using Localization.induction_on with | H y' =>
  rcases x' with ⟨a₁, u₁⟩
  rcases y' with ⟨a₂, u₂⟩
  rw [Localization.mk_mul, locEquiv_mk, locEquiv_mk, locEquiv_mk]
  apply ext
  let m (u : U) : sigmaImageSubmonoid n R U := ⟨sigmaVal n u.1, u.1, u.2, rfl⟩
  let m12 : sigmaImageSubmonoid n R U :=
    ⟨sigmaVal n (circFun n u₁.1 u₂.1), circFun n u₁.1 u₂.1, (u₁ * u₂).2, rfl⟩
  change Localization.mk ((circFun n a₁ a₂).val - (circFun n u₁.1 u₂.1).val) m12 =
    Localization.mk (a₁.val - u₁.1.val) (m u₁) +
      Localization.mk (a₂.val - u₂.1.val) (m u₂) -
      ((n + 1 : ℕ) : Localization (sigmaImageSubmonoid n R U)) *
        Localization.mk (a₁.val - u₁.1.val) (m u₁) *
        Localization.mk (a₂.val - u₂.1.val) (m u₂)
  rw [Localization.add_mk, mul_assoc, Localization.mk_mul]
  have hcast : ((n + 1 : ℕ) : Localization (sigmaImageSubmonoid n R U)) =
      Localization.mk ((n + 1 : ℕ) : R) 1 := by
    rw [Localization.mk_one_eq_algebraMap, map_natCast]
  rw [hcast, Localization.mk_mul]
  conv_rhs => rw [sub_eq_add_neg, Localization.neg_mk, Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  have hm12 : (m12 : R) = sigmaVal n u₁.1 * sigmaVal n u₂.1 := sigmaVal_circ n u₁.1 u₂.1
  dsimp only [Submonoid.coe_mul, Submonoid.coe_one, m]
  rw [hm12, ← circFun_val_sub_circFun_val_prod a₁ a₂ u₁.1 u₂.1]
  ring

/-- The `n`-ary elliptic ring structure on the `∘ₙ`-localization `@Localization (NEll n R) _ U`,
transporting `op` along `locEquiv` while keeping `circ = (*)` and `one = 1`. -/
@[instance_reducible]
noncomputable def locNaryEllipticRing (n : ℕ) (R : Type*) [CommRing R] [hn : Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass) :
    NaryEllipticRing n (@Localization (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)) U) :=
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  { op := fun a ↦ (locEquiv n R U).symm (op (fun i ↦ locEquiv n R U (a i)))
    two_le := hn.out
    eg1 := fun σ a ↦ by
      apply (locEquiv n R U).injective
      simp only [(locEquiv n R U).apply_symm_apply]
      exact eg1 σ (fun i ↦ locEquiv n R U (a i))
    eg2 := fun a s ↦ by
      apply (locEquiv n R U).injective
      have hc : ∀ (t : Localization U) (u : Fin (n - 1) → Localization U),
          (fun i ↦ locEquiv n R U (consN (Nat.le_of_succ_le hn.out) t u i)) =
            consN (Nat.le_of_succ_le hn.out) (locEquiv n R U t)
              (fun i ↦ locEquiv n R U (u i)) :=
        fun t u ↦ comp_consN (locEquiv n R U) (Nat.le_of_succ_le hn.out) t u
      simp only [(locEquiv n R U).apply_symm_apply, hc]
      exact op_consN_op_consN (Nat.le_of_succ_le hn.out)
        (fun j ↦ locEquiv n R U (a j)) (locEquiv n R U s)
    eg3 := fun x y w z ↦ by
      apply (locEquiv n R U).injective
      have hn1 : 1 ≤ n := Nat.le_of_succ_le hn.out
      have hc : ∀ (t : Localization U) (u : Fin (n - 1) → Localization U),
          (fun i ↦ locEquiv n R U (consN hn1 t u i)) =
            consN hn1 (locEquiv n R U t) (fun i ↦ locEquiv n R U (u i)) :=
        fun t u ↦ comp_consN (locEquiv n R U) hn1 t u
      have hs : ∀ (u : Fin (n - 1) → Localization U) (t : Localization U),
          (fun i ↦ locEquiv n R U (snocN hn1 u t i)) =
            snocN hn1 (fun i ↦ locEquiv n R U (u i)) (locEquiv n R U t) :=
        fun u t ↦ comp_snocN (locEquiv n R U) hn1 u t
      simp only [(locEquiv n R U).apply_symm_apply, hs, hc]
      exact eg3 (fun i ↦ locEquiv n R U (x i)) (fun i ↦ locEquiv n R U (y i))
        (fun i ↦ locEquiv n R U (w i)) (locEquiv n R U z)
    circ := (· * ·)
    one := 1
    circ_assoc := mul_assoc
    one_circ := one_mul
    circ_comm := mul_comm
    distrib_right := fun a b ↦ by
      apply (locEquiv n R U).injective
      have hlhs : locEquiv n R U (((locEquiv n R U).symm
            (op (fun i ↦ locEquiv n R U (a i)))) * b) =
          NaryEllipticRing.circ n (op (fun i ↦ locEquiv n R U (a i))) (locEquiv n R U b) := by
        rw [locEquiv_mul, (locEquiv n R U).apply_symm_apply]
      have hrhs : locEquiv n R U ((locEquiv n R U).symm
            (op (fun i ↦ locEquiv n R U (a i * b)))) =
          op (fun i ↦ locEquiv n R U (a i * b)) :=
        (locEquiv n R U).apply_symm_apply _
      change locEquiv n R U (((locEquiv n R U).symm
          (op (fun i ↦ locEquiv n R U (a i)))) * b) =
        locEquiv n R U ((locEquiv n R U).symm (op (fun i ↦ locEquiv n R U (a i * b))))
      rw [hlhs, hrhs, distrib_right]
      congr 1
      funext i
      exact (locEquiv_mul n R U (a i) b).symm }

/-- Canonical isomorphism of `n`-ary elliptic rings between `@Localization (NEll n R) _ U` and
`NEll n (Localization (sigmaImageSubmonoid n R U))`. -/
noncomputable def locToNEllEquiv (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass) :
    let _ := locNaryEllipticRing n R U
    NaryEllipticRingEquiv n
      (@Localization (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)) U)
      (NEll n (Localization (sigmaImageSubmonoid n R U))) :=
  let _ := locNaryEllipticRing n R U
  { toEquiv := locEquiv n R U
    map_op' := fun a ↦ by
      change locEquiv n R U ((locEquiv n R U).symm (op (fun i ↦ locEquiv n R U (a i)))) =
        op (locEquiv n R U ∘ a)
      rw [(locEquiv n R U).apply_symm_apply]
      rfl
    map_one' := locEquiv_one n R U
    map_circ' := fun x y ↦ locEquiv_mul n R U x y }

@[simp]
theorem locOp_mk (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)]
    (U : @Submonoid (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMulOneClass)
    (a : Fin n → NEll n R) (u : Fin n → U) :
    let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
    let prodU : U := ∏ i : Fin n, u i
    let sHat : Fin n → R := fun i ↦ ∏ j ∈ Finset.univ.erase i, sigmaVal n (u j).1
    (locNaryEllipticRing n R U).op (fun i ↦ Localization.mk (a i) (u i)) =
      Localization.mk
        ⟨1 - (n : R) * (prodU : NEll n R).val -
          ∑ i : Fin n, sHat i * ((a i).val - (u i).1.val)⟩
        prodU := by
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  let prodU : U := ∏ i : Fin n, u i
  let sHat : Fin n → R := fun i ↦ ∏ j ∈ Finset.univ.erase i, sigmaVal n (u j).1
  apply (locEquiv n R U).injective
  have hlhs : locEquiv n R U
        ((locNaryEllipticRing n R U).op (fun i ↦ Localization.mk (a i) (u i))) =
      op (fun i ↦ locEquiv n R U (Localization.mk (a i) (u i))) :=
    (locEquiv n R U).apply_symm_apply _
  rw [hlhs, locEquiv_mk]
  apply ext
  simp_rw [locEquiv_mk]
  rw [val_op]
  let m (v : U) : sigmaImageSubmonoid n R U := ⟨sigmaVal n v.1, v.1, v.2, rfl⟩
  change 1 - ∑ i : Fin n, Localization.mk ((a i).val - (u i).1.val) (m (u i)) =
    Localization.mk ((1 - (n : R) * (prodU : NEll n R).val -
      ∑ i : Fin n, sHat i * ((a i).val - (u i).1.val)) - (prodU : NEll n R).val) (m prodU)
  have hnumer : (1 - (n : R) * (prodU : NEll n R).val -
      ∑ i : Fin n, sHat i * ((a i).val - (u i).1.val)) - (prodU : NEll n R).val =
      sigmaVal n prodU.1 - ∑ i : Fin n, sHat i * ((a i).val - (u i).1.val) := by
    simp only [sigmaVal]; push_cast; ring
  rw [hnumer]
  conv_rhs =>
    rw [sub_eq_add_neg, ← Localization.add_mk_self,
      show Localization.mk (sigmaVal n prodU.1) (m prodU) = 1 from Localization.mk_self (m prodU)]
  rw [sub_eq_add_neg]
  congr 1
  rw [← Localization.neg_mk]
  congr 1
  rw [Localization.mk_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod_sig : sigmaVal n prodU.1 = sigmaVal n (u i).1 * sHat i := by
    have hprod_u : (prodU : NEll n R) = (u i).1 * ∏ j ∈ Finset.univ.erase i, (u j).1 := by
      have h1 : prodU = u i * ∏ j ∈ Finset.univ.erase i, u j :=
        (Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i)).symm
      simpa [Submonoid.coe_mul, Submonoid.coe_prod] using congrArg Subtype.val h1
    have hmap := congrArg (sigmaHom n R) hprod_u
    simpa only [sHat, map_mul, map_prod, sigmaHom_apply] using hmap
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  dsimp only [Submonoid.coe_one, m]
  rw [one_mul, one_mul, hprod_sig]
  ring

/-- Sharp localization isomorphism for standard `n`-ary elliptic rings: if every element of
`T : Submonoid R` lies in the image of `Σₙ`, then localizing `(NEll n R, ∘ₙ, 0)` at
`U := T.comap (sigmaHom n R)` is canonically isomorphic to `NEll n (Localization T)`. -/
noncomputable def localization_naryEllipticRingEquiv (n : ℕ) (R : Type*) [CommRing R]
    [Fact (2 ≤ n)] (T : Submonoid R) (hT : ∀ t ∈ T, ∃ u : NEll n R, sigmaVal n u = t) :
    let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
    let U := T.comap (sigmaHom n R)
    let _ := locNaryEllipticRing n R U
    NaryEllipticRingEquiv n (@Localization (NEll n R) _ U) (NEll n (Localization T)) :=
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  let U : Submonoid (NEll n R) := T.comap (sigmaHom n R)
  let _ := locNaryEllipticRing n R U
  have hUT : (sigmaImageSubmonoid n R U).map (RingEquiv.refl R).toMonoidHom = T := by
    ext t
    simp only [Submonoid.mem_map, sigmaImageSubmonoid]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact hu
    · intro ht; rcases hT t ht with ⟨u, rfl⟩; exact ⟨sigmaVal n u, ⟨u, ht, rfl⟩, rfl⟩
  let e_ring : Localization (sigmaImageSubmonoid n R U) ≃+* Localization T :=
    IsLocalization.ringEquivOfRingEquiv (Localization (sigmaImageSubmonoid n R U))
      (Localization T) (RingEquiv.refl R) hUT
  (locToNEllEquiv n R U).trans (NEll.mapEquiv e_ring)

end LocalizationNEll

/-! ### Norm Divisibility and the Ideal Lift `J(fa)` -/

/-- Explicit quotient witness for norm divisibility: if `Σₙ(a) = Σₙ(p) * k`, then
`r = a - p * k` satisfies `a = p ∘ₙ r` and `Σₙ(r) = k`. -/
theorem circDvd_witness_of_sigmaVal_dvd {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    {a p : NEll n R} {k : R} (hk : sigmaVal n a = sigmaVal n p * k) :
    a = NaryEllipticRing.circ n p ⟨a.val - p.val * k⟩ ∧
      sigmaVal n (⟨a.val - p.val * k⟩ : NEll n R) = k := by
  have hsig : sigmaVal n (⟨a.val - p.val * k⟩ : NEll n R) = k := by
    simp only [sigmaVal]
    calc
      1 - ((n + 1 : ℕ) : R) * (a.val - p.val * k)
        = (1 - ((n + 1 : ℕ) : R) * a.val) + ((n + 1 : ℕ) : R) * p.val * k := by ring
      _ = sigmaVal n a + (1 - sigmaVal n p) * k := by simp [sigmaVal]
      _ = sigmaVal n p * k + (1 - sigmaVal n p) * k := by rw [hk]
      _ = k := by ring
  refine ⟨?_, hsig⟩
  apply ext
  rw [val_circ]
  have hmul : ((n + 1 : ℕ) : R) * (a.val - p.val * k) = 1 - k := by
    calc
      ((n + 1 : ℕ) : R) * (a.val - p.val * k) = 1 - sigmaVal n ⟨a.val - p.val * k⟩ := by
        simp [sigmaVal]
      _ = 1 - k := by rw [hsig]
  calc
    a.val = a.val + p.val * ((1 - k) - ((n + 1 : ℕ) : R) * (a.val - p.val * k)) := by
      rw [hmul, sub_self, mul_zero, add_zero]
    _ = p.val + (a.val - p.val * k) -
        ((n + 1 : ℕ) : R) * p.val * (a.val - p.val * k) := by ring

/-- Norm divisibility in `NEll n R`: for any commutative ring `R` and `a, p : NEll n R`,
`p ∣ₙ a` in `NEll n R` iff `Σₙ(p) ∣ Σₙ(a)` in `R`. -/
theorem circDvd_iff_sigmaVal_dvd {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (a p : NEll n R) :
    CircDvd n p a ↔ sigmaVal n p ∣ sigmaVal n a := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨sigmaVal n r, sigmaVal_circ n p r⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨a.val - p.val * k⟩, (circDvd_witness_of_sigmaVal_dvd hk).1⟩

theorem principal_le_principal_iff {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (a p : NEll n R) :
    NaryEllipticIdeal.principal n a ≤ NaryEllipticIdeal.principal n p ↔
      Ideal.span {sigmaVal n a} ≤ Ideal.span {sigmaVal n p} := by
  rw [NaryEllipticIdeal.principal_le_iff, Ideal.span_singleton_le_span_singleton,
    circDvd_iff_sigmaVal_dvd a p]

/-- For any ideal `fa : Ideal R`, `liftIdeal n fa := Σₙ⁻¹(fa) = { x | 1 - (n + 1) * x ∈ fa }`
is an `n`-ary elliptic ideal of `NEll n R`. -/
def liftIdeal (n : ℕ) {R : Type*} [CommRing R] [Fact (2 ≤ n)] (fa : Ideal R) :
    NaryEllipticIdeal n (NEll n R) where
  carrier := { x : NEll n R | sigmaVal n x ∈ fa }
  op_mem' x hx := by
    change sigmaVal n (op x) ∈ fa
    have hsum : sigmaVal n (op x) = -(∑ i : Fin n, sigmaVal n (x i)) := by
      simp only [sigmaVal, val_op, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      push_cast; ring
    rw [hsum]
    exact fa.neg_mem (fa.sum_mem fun i _ ↦ hx i)
  circ_mem' a r hr := by
    change sigmaVal n (NaryEllipticRing.circ n a r) ∈ fa
    change sigmaVal n (circFun n a r) ∈ fa
    rw [sigmaVal_circ]
    exact fa.mul_mem_left (sigmaVal n a) hr

@[simp]
theorem mem_liftIdeal {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (fa : Ideal R)
    (x : NEll n R) : x ∈ liftIdeal n fa ↔ sigmaVal n x ∈ fa :=
  Iff.rfl

/-- `J(fa) = NEll n R` iff `fa = ⊤`. -/
theorem liftIdeal_eq_top_iff {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (fa : Ideal R) :
    liftIdeal n fa = ⊤ ↔ fa = ⊤ := by
  rw [NaryEllipticIdeal.eq_top_iff_one_mem, Ideal.eq_top_iff_one, mem_liftIdeal]
  change sigmaVal n ⟨0⟩ ∈ fa ↔ 1 ∈ fa
  rw [sigmaVal_zero]

theorem mem_liftIdeal_bot_iff {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (x : NEll n R) :
    x ∈ liftIdeal n (⊥ : Ideal R) ↔ ((n + 1 : ℕ) : R) * x.val = 1 := by
  rw [mem_liftIdeal, Ideal.mem_bot, sigmaVal, sub_eq_zero]
  exact eq_comm

theorem liftIdeal_bot_nonempty_iff {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] :
    (liftIdeal n (⊥ : Ideal R) : Set (NEll n R)).Nonempty ↔ IsUnit ((n + 1 : ℕ) : R) := by
  constructor
  · rintro ⟨x, hx⟩
    exact isUnit_iff_exists_inv.mpr ⟨x.val, (mem_liftIdeal_bot_iff x).mp hx⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨(u⁻¹ : Rˣ)⟩, (mem_liftIdeal_bot_iff _).mpr ?_⟩
    rw [← hu]
    exact_mod_cast Units.mul_inv u

theorem liftIdeal_bot_eq_singleton_of_isUnit {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    {z : R} (hz : ((n + 1 : ℕ) : R) * z = 1) :
    (liftIdeal n (⊥ : Ideal R) : Set (NEll n R)) = {⟨z⟩} := by
  ext x
  change x ∈ liftIdeal n (⊥ : Ideal R) ↔ x = ⟨z⟩
  rw [mem_liftIdeal_bot_iff]
  constructor
  · intro hx
    apply ext
    calc
      x.val = 1 * x.val := (one_mul _).symm
      _ = (z * ((n + 1 : ℕ) : R)) * x.val := by rw [mul_comm z, hz]
      _ = z * (((n + 1 : ℕ) : R) * x.val) := by rw [mul_assoc]
      _ = z * 1 := by rw [hx]
      _ = z := mul_one z
  · rintro rfl
    exact hz

theorem liftIdeal_mono {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] :
    Monotone (liftIdeal n (R := R)) := by
  intro fa fb h x hx
  exact h hx

theorem liftIdeal_nonempty_iff {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (fa : Ideal R) :
    (liftIdeal n fa : Set (NEll n R)).Nonempty ↔
      ∃ t : R, 1 + ((n + 1 : ℕ) : R) * t ∈ fa := by
  constructor
  · rintro ⟨⟨x⟩, hx⟩
    exact ⟨-x, by simpa [mem_liftIdeal, sigmaVal, sub_eq_add_neg, mul_neg] using hx⟩
  · rintro ⟨t, ht⟩
    exact ⟨⟨-t⟩, by simpa [mem_liftIdeal, sigmaVal, sub_eq_add_neg, mul_neg] using ht⟩

/-- For `R = ℤ` and any prime `p ∣ n + 1`, `liftIdeal n (Ideal.span {p}) = ⊥`. -/
theorem liftIdeal_int_eq_bot_of_dvd {n : ℕ} [Fact (2 ≤ n)] {p : ℤ} (hp : Prime p)
    (hdvd : p ∣ (n + 1 : ℤ)) :
    liftIdeal n (Ideal.span {p}) = ⊥ := by
  ext ⟨x⟩
  rw [NaryEllipticIdeal.mem_carrier, mem_liftIdeal, Ideal.mem_span_singleton]
  change _ ↔ (⟨x⟩ : NEll n ℤ) ∈ (⊥ : NaryEllipticIdeal n (NEll n ℤ))
  simp only [NaryEllipticIdeal.mem_bot, iff_false]
  intro hpx
  have hp1 : p ∣ 1 := by
    have hmul : p ∣ (n + 1 : ℤ) * x := dvd_mul_of_dvd_left hdvd x
    have hsub : sigmaVal n (⟨x⟩ : NEll n ℤ) + (n + 1 : ℤ) * x = 1 := by
      simp only [sigmaVal]; push_cast; ring
    rw [← hsub]
    exact dvd_add hpx hmul
  exact hp.not_isUnit (isUnit_of_dvd_one hp1)

/-- If `p : Ideal R` is a prime ideal, then `liftIdeal n p` is a `∘ₙ`-prime ideal of
`NEll n R`. -/
theorem isNaryPrimeIdeal_liftIdeal {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    {p : Ideal R} [hp : p.IsPrime] :
    IsNaryPrimeIdeal (liftIdeal n p) := by
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · rw [ne_eq, liftIdeal_eq_top_iff]
    exact hp.ne_top
  · rw [mem_liftIdeal] at hab ⊢
    change sigmaVal n (circFun n a b) ∈ p at hab
    rw [sigmaVal_circ] at hab
    exact hp.mem_or_mem hab

/-! ### Arithmetic of `NEll n R` -/

section ArithmeticR

/-- Characterization of `∘ₙ`-units: `u : NEll n R` is a `∘ₙ`-unit iff `Σₙ(u) ∈ Rˣ`. -/
theorem isCircUnit_iff_isUnit_sigmaVal {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (u : NEll n R) :
    IsCircUnit n u ↔ IsUnit (sigmaVal n u) := by
  constructor
  · rintro ⟨v, hv⟩
    have h1 := congrArg (sigmaVal n) hv
    change sigmaVal n (circFun n u v) = sigmaVal n ⟨0⟩ at h1
    rw [sigmaVal_circ, sigmaVal_zero] at h1
    exact isUnit_iff_exists_inv.mpr ⟨sigmaVal n v, h1⟩
  · rintro ⟨w, hw⟩
    refine ⟨⟨-u.val * (w⁻¹ : Rˣ)⟩, ?_⟩
    apply ext
    rw [val_circ, val_one]
    have hsig : ((n + 1 : ℕ) : R) * u.val = 1 - (w : R) := by
      have h0 : sigmaVal n u = (w : R) := hw.symm
      simp only [sigmaVal] at h0
      calc
        ((n + 1 : ℕ) : R) * u.val = 1 - (1 - ((n + 1 : ℕ) : R) * u.val) := by ring
        _ = 1 - (w : R) := by rw [h0]
    calc
      u.val + (-u.val * (w⁻¹ : Rˣ)) -
          ((n + 1 : ℕ) : R) * u.val * (-u.val * (w⁻¹ : Rˣ))
        = u.val - u.val * (w⁻¹ : Rˣ) * (1 - ((n + 1 : ℕ) : R) * u.val) := by ring
      _ = u.val - u.val * (w⁻¹ : Rˣ) * (1 - (1 - (w : R))) := by rw [hsig]
      _ = u.val - u.val * ((w⁻¹ : Rˣ) * (w : R)) := by ring
      _ = u.val - u.val * 1 := by rw [Units.inv_mul]
      _ = 0 := by ring

/-- Group homomorphism restricting `Σₙ` to the `∘ₙ`-unit group `(NEll n R)ˣ →* Rˣ`. -/
def unitsSigmaHom (n : ℕ) (R : Type*) [CommRing R] [Fact (2 ≤ n)] :
    @Units (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMonoid →* Rˣ :=
  let _ := NaryEllipticRing.toCommMonoid n (NEll n R)
  Units.map (sigmaHom n R)

@[simp]
theorem unitsSigmaHom_apply {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (u : @Units (NEll n R) (NaryEllipticRing.toCommMonoid n (NEll n R)).toMonoid) :
    ((unitsSigmaHom n R u : Rˣ) : R) = sigmaVal n (u : NEll n R) :=
  rfl

/-- Cancellation criterion via `Σₙ`: for `a, b, c : NEll n R`,
`a ∘ₙ b = a ∘ₙ c ↔ (b.val - c.val) * Σₙ(a) = 0`. -/
theorem circ_eq_circ_iff {n : ℕ} {R : Type*} [CommRing R] (a b c : NEll n R) :
    circFun n a b = circFun n a c ↔ (b.val - c.val) * sigmaVal n a = 0 := by
  have hid : (b.val - c.val) * sigmaVal n a =
      (a.val + b.val - ((n + 1 : ℕ) : R) * a.val * b.val) -
        (a.val + c.val - ((n + 1 : ℕ) : R) * a.val * c.val) := by
    simp only [sigmaVal]; ring
  constructor
  · intro h
    have hv := congrArg NEll.val h
    change a.val + b.val - ((n + 1 : ℕ) : R) * a.val * b.val =
      a.val + c.val - ((n + 1 : ℕ) : R) * a.val * c.val at hv
    rw [hid, hv, sub_self]
  · intro h
    apply ext
    change a.val + b.val - ((n + 1 : ℕ) : R) * a.val * b.val =
      a.val + c.val - ((n + 1 : ℕ) : R) * a.val * c.val
    rw [hid] at h
    exact sub_eq_zero.mp h

/-- Equivalence `Σₙ(a) = 0 ↔ IsAbsorbing n a` in `NEll n R`. -/
theorem sigmaVal_eq_zero_iff_isAbsorbing {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (a : NEll n R) :
    sigmaVal n a = 0 ↔ IsAbsorbing n a := by
  constructor
  · intro h b
    have hmul : ((n + 1 : ℕ) : R) * a.val = 1 := by
      simp only [sigmaVal] at h
      exact (sub_eq_zero.mp h).symm
    apply ext
    rw [val_circ]
    calc
      a.val + b.val - ((n + 1 : ℕ) : R) * a.val * b.val = a.val + b.val - 1 * b.val := by
        rw [hmul]
      _ = a.val := by ring
  · intro h
    have h1 := congrArg NEll.val (h ⟨1⟩)
    rw [val_circ] at h1
    simp only [sigmaVal]
    calc
      1 - ((n + 1 : ℕ) : R) * a.val
        = (a.val + 1 - ((n + 1 : ℕ) : R) * a.val * 1) - a.val := by ring
      _ = a.val - a.val := by rw [h1]
      _ = 0 := sub_self _

/-- `NEll n R` is `∘ₙ`-cancellative iff no nonzero element in `range Σₙ` is a zero-divisor
in `R`. -/
theorem isNaryCancellative_iff {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] :
    IsNaryCancellative n (NEll n R) ↔
      ∀ a b : R, (∃ x : NEll n R, sigmaVal n x = a) → a ≠ 0 → b * a = 0 → b = 0 := by
  constructor
  · rintro hcan a b ⟨x, rfl⟩ hne hmul
    have hcirc : NaryEllipticRing.circ n x ⟨b⟩ = NaryEllipticRing.circ n x ⟨0⟩ :=
      (circ_eq_circ_iff x ⟨b⟩ ⟨0⟩).mpr (by simpa using hmul)
    rcases hcan x ⟨b⟩ ⟨0⟩ hcirc with h0 | habs
    · exact congrArg NEll.val h0
    · exact absurd ((sigmaVal_eq_zero_iff_isAbsorbing x).mpr habs) hne
  · intro hreg a b c hab
    have hmul : (b.val - c.val) * sigmaVal n a = 0 := (circ_eq_circ_iff a b c).mp hab
    by_cases h0 : sigmaVal n a = 0
    · exact Or.inr ((sigmaVal_eq_zero_iff_isAbsorbing a).mp h0)
    · left
      apply ext
      exact sub_eq_zero.mp (hreg (sigmaVal n a) (b.val - c.val) ⟨a, rfl⟩ h0 hmul)

/-- Primality characterization via `Σₙ`: `p : NEll n R` is `∘ₙ`-prime iff `Σₙ(p)` is not a
unit in `R` and is prime inside the submonoid `range Σₙ = 1 + (n + 1)R`. -/
theorem isNaryPrime_iff_sigmaVal {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (p : NEll n R) :
    IsNaryPrime n p ↔
      ¬ IsUnit (sigmaVal n p) ∧
        ∀ s t : R, (∃ a : NEll n R, sigmaVal n a = s) →
          (∃ b : NEll n R, sigmaVal n b = t) →
          sigmaVal n p ∣ s * t → sigmaVal n p ∣ s ∨ sigmaVal n p ∣ t := by
  rw [isNaryPrime_iff, isCircUnit_iff_isUnit_sigmaVal]
  constructor
  · rintro ⟨hnu, hp⟩
    refine ⟨hnu, fun s t ⟨a, ha⟩ ⟨b, hb⟩ hst ↦ ?_⟩
    subst ha hb
    have hst' : CircDvd n p (NaryEllipticRing.circ n a b) := by
      rw [circDvd_iff_sigmaVal_dvd]
      change sigmaVal n p ∣ sigmaVal n (circFun n a b)
      rw [sigmaVal_circ]
      exact hst
    rcases hp a b hst' with ha | hb
    · exact Or.inl ((circDvd_iff_sigmaVal_dvd a p).mp ha)
    · exact Or.inr ((circDvd_iff_sigmaVal_dvd b p).mp hb)
  · rintro ⟨hnu, hp⟩
    refine ⟨hnu, fun a b hab ↦ ?_⟩
    rw [circDvd_iff_sigmaVal_dvd] at hab
    change sigmaVal n p ∣ sigmaVal n (circFun n a b) at hab
    rw [sigmaVal_circ] at hab
    rw [circDvd_iff_sigmaVal_dvd, circDvd_iff_sigmaVal_dvd]
    exact hp (sigmaVal n a) (sigmaVal n b) ⟨a, rfl⟩ ⟨b, rfl⟩ hab

/-- If `Σₙ(p)` is a prime element of `R`, then `p` is `∘ₙ`-prime in `NEll n R`. -/
theorem isNaryPrime_of_prime_sigmaVal {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    {p : NEll n R} (hp : Prime (sigmaVal n p)) :
    IsNaryPrime n p := by
  rw [isNaryPrime_iff_sigmaVal]
  exact ⟨hp.not_isUnit, fun _ _ _ _ hst ↦ hp.dvd_or_dvd hst⟩

/-- Irreducibility characterization via `Σₙ`: `p : NEll n R` is `∘ₙ`-irreducible iff `Σₙ(p)`
is not a unit in `R` and cannot be factored as `Σₙ(p) = Σₙ(a) * Σₙ(b)` with non-unit elements
`a, b : NEll n R`. -/
theorem isNaryIrreducible_iff_sigmaVal {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    (p : NEll n R) :
    IsNaryIrreducible n p ↔
      ¬ IsUnit (sigmaVal n p) ∧
        ∀ a b : NEll n R, sigmaVal n p = sigmaVal n a * sigmaVal n b →
          IsUnit (sigmaVal n a) ∨ IsUnit (sigmaVal n b) := by
  constructor
  · rintro ⟨hnu, hp⟩
    refine ⟨(isCircUnit_iff_isUnit_sigmaVal p).not.mp hnu, fun a b hab ↦ ?_⟩
    let c : NEll n R := ⟨p.val - (circFun n a b).val⟩
    have hc_sig : sigmaVal n c = 1 := by
      have hcirc : sigmaVal n (circFun n a b) = sigmaVal n p := by
        rw [sigmaVal_circ, hab]
      have h0 : 1 - ((n + 1 : ℕ) : R) * (circFun n a b).val =
          1 - ((n + 1 : ℕ) : R) * p.val := hcirc
      simp only [c, sigmaVal]
      calc
        1 - ((n + 1 : ℕ) : R) * (p.val - (circFun n a b).val)
          = 1 + (1 - ((n + 1 : ℕ) : R) * p.val) -
              (1 - ((n + 1 : ℕ) : R) * (circFun n a b).val) := by ring
        _ = 1 + (1 - ((n + 1 : ℕ) : R) * (circFun n a b).val) -
              (1 - ((n + 1 : ℕ) : R) * (circFun n a b).val) := by rw [← h0]
        _ = 1 := by ring
    have hmul : p = NaryEllipticRing.circ n a (NaryEllipticRing.circ n b c) := by
      have hbc : NaryEllipticRing.circ n (NaryEllipticRing.circ n a b) c = p := by
        apply ext
        rw [val_circ]
        have hcsig : ((n + 1 : ℕ) : R) * c.val = 0 := by
          have hc0 : 1 - ((n + 1 : ℕ) : R) * c.val = 1 := hc_sig
          calc
            ((n + 1 : ℕ) : R) * c.val = 1 - (1 - ((n + 1 : ℕ) : R) * c.val) := by ring
            _ = 1 - 1 := by rw [hc0]
            _ = 0 := sub_self 1
        change (circFun n a b).val + c.val -
            ((n + 1 : ℕ) : R) * (circFun n a b).val * c.val = p.val
        have hmul0 : ((n + 1 : ℕ) : R) * (circFun n a b).val * c.val =
            (circFun n a b).val * (((n + 1 : ℕ) : R) * c.val) := by ring
        rw [hmul0, hcsig, mul_zero, sub_zero]
        dsimp only [c]
        ring
      rw [← hbc]
      exact @circ_assoc n (NEll n R) _ a b c
    rcases hp a (NaryEllipticRing.circ n b c) hmul with ha | hbc
    · exact Or.inl ((isCircUnit_iff_isUnit_sigmaVal a).mp ha)
    · have hbc_u : IsUnit (sigmaVal n (NaryEllipticRing.circ n b c)) :=
        (isCircUnit_iff_isUnit_sigmaVal _).mp hbc
      change IsUnit (sigmaVal n (circFun n b c)) at hbc_u
      rw [sigmaVal_circ, hc_sig, mul_one] at hbc_u
      exact Or.inr hbc_u
  · rintro ⟨hnu, hp⟩
    refine ⟨fun hpu ↦ hnu ((isCircUnit_iff_isUnit_sigmaVal p).mp hpu), fun a b hab ↦ ?_⟩
    have hsig : sigmaVal n p = sigmaVal n a * sigmaVal n b := by
      rw [← sigmaVal_circ]; exact congrArg (sigmaVal n) hab
    rcases hp a b hsig with ha | hb
    · exact Or.inl ((isCircUnit_iff_isUnit_sigmaVal a).mpr ha)
    · exact Or.inr ((isCircUnit_iff_isUnit_sigmaVal b).mpr hb)

/-- In any commutative ring `R`, `IsCoprime (Σₙ(r)) ((n + 1 : ℕ) : R)` holds for all
`r : NEll n R`. -/
theorem isCoprime_sigmaVal_natCast (n : ℕ) {R : Type*} [CommRing R] (r : NEll n R) :
    IsCoprime (sigmaVal n r) ((n + 1 : ℕ) : R) :=
  ⟨1, r.val, by simp only [sigmaVal, one_mul]; ring⟩

/-- Let `R` be a UFD (`[CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]`)
in which `n + 1` is not a unit (`¬ IsUnit ((n + 1 : ℕ) : R)`). For any `p : NEll n R`,
`p` is `∘ₙ`-prime iff `Σₙ(p)` is irreducible in `R`. -/
theorem isNaryPrime_iff_irreducible_sigmaVal {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Fact (2 ≤ n)] (hn_nonunit : ¬ IsUnit ((n + 1 : ℕ) : R))
    (p : NEll n R) :
    IsNaryPrime n p ↔ Irreducible (sigmaVal n p) := by
  constructor
  · intro hp
    rw [isNaryPrime_iff_sigmaVal] at hp
    rcases hp with ⟨hnu, hprime⟩
    have hp0 : sigmaVal n p ≠ 0 := by
      intro h0
      have hcop := isCoprime_sigmaVal_natCast n p
      rw [h0] at hcop
      rcases hcop with ⟨_, v, hv⟩
      rw [mul_zero, zero_add, mul_comm] at hv
      exact hn_nonunit (isUnit_iff_exists_inv.mpr ⟨v, hv⟩)
    refine ⟨hnu, fun {a b} hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h ↦ by rw [h, zero_mul] at hab; exact hp0 hab
    have hb0 : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hab; exact hp0 hab
    let s_el : NEll n R := ⟨p.val - a⟩
    let t_el : NEll n R := ⟨p.val - b⟩
    have hs : sigmaVal n s_el = a * (b + ((n + 1 : ℕ) : R)) := by
      have h1 : 1 - ((n + 1 : ℕ) : R) * p.val = a * b := hab
      simp only [s_el, sigmaVal]
      calc
        1 - ((n + 1 : ℕ) : R) * (p.val - a)
          = (1 - ((n + 1 : ℕ) : R) * p.val) + ((n + 1 : ℕ) : R) * a := by ring
        _ = a * b + ((n + 1 : ℕ) : R) * a := by rw [h1]
        _ = a * (b + ((n + 1 : ℕ) : R)) := by ring
    have ht : sigmaVal n t_el = b * (a + ((n + 1 : ℕ) : R)) := by
      have h1 : 1 - ((n + 1 : ℕ) : R) * p.val = a * b := hab
      simp only [t_el, sigmaVal]
      calc
        1 - ((n + 1 : ℕ) : R) * (p.val - b)
          = (1 - ((n + 1 : ℕ) : R) * p.val) + ((n + 1 : ℕ) : R) * b := by ring
        _ = a * b + ((n + 1 : ℕ) : R) * b := by rw [h1]
        _ = b * (a + ((n + 1 : ℕ) : R)) := by ring
    have hdvd_st : sigmaVal n p ∣ sigmaVal n s_el * sigmaVal n t_el := by
      rw [hs, ht, hab]
      exact ⟨(b + ((n + 1 : ℕ) : R)) * (a + ((n + 1 : ℕ) : R)), by ring⟩
    have hcop_ab : IsCoprime (a * b) ((n + 1 : ℕ) : R) := by
      simpa only [hab] using isCoprime_sigmaVal_natCast n p
    have unit_of_dvd : ∀ {x y : R}, x ≠ 0 → sigmaVal n p = x * y →
        IsCoprime y ((n + 1 : ℕ) : R) →
        sigmaVal n p ∣ x * (y + ((n + 1 : ℕ) : R)) → IsUnit y := by
      intro x y hx0 hxy hcop ⟨k, hk⟩
      have hmul : x * (y + ((n + 1 : ℕ) : R)) = x * (y * k) := by
        calc
          x * (y + ((n + 1 : ℕ) : R)) = sigmaVal n p * k := hk
          _ = x * (y * k) := by rw [hxy, mul_assoc]
      have hyk := mul_left_cancel₀ hx0 hmul
      have hy_dvd : y ∣ ((n + 1 : ℕ) : R) := ⟨k - 1, by
        calc
          ((n + 1 : ℕ) : R) = (y + ((n + 1 : ℕ) : R)) - y := by ring
          _ = y * k - y := by rw [hyk]
          _ = y * (k - 1) := by ring⟩
      rcases hcop with ⟨u, v, huv⟩
      rcases hy_dvd with ⟨m, hm⟩
      exact isUnit_iff_exists_inv.mpr ⟨u + v * m, by
        calc
          y * (u + v * m) = u * y + v * (y * m) := by ring
          _ = u * y + v * ((n + 1 : ℕ) : R) := by rw [← hm]
          _ = 1 := huv⟩
    rcases hprime (sigmaVal n s_el) (sigmaVal n t_el) ⟨s_el, rfl⟩ ⟨t_el, rfl⟩ hdvd_st with
      hdvds | hdvdt
    · exact Or.inr (unit_of_dvd ha0 hab (IsCoprime.mul_left_iff.mp hcop_ab).2 (hs ▸ hdvds))
    · exact Or.inl (unit_of_dvd hb0 (hab.trans (mul_comm a b))
        (IsCoprime.mul_left_iff.mp hcop_ab).1 (ht ▸ hdvdt))
  · intro hirr
    exact isNaryPrime_of_prime_sigmaVal (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)

/-- Characterization of `∘ₙ`-idempotents in `NEll n R`: `a` is `∘ₙ`-idempotent iff
`a.val * Σₙ(a) = 0`. -/
theorem isCircIdempotent_iff {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] (a : NEll n R) :
    IsCircIdempotent n a ↔ a.val * sigmaVal n a = 0 := by
  have hid : a.val * sigmaVal n a =
      (a.val + a.val - ((n + 1 : ℕ) : R) * a.val * a.val) - a.val := by
    simp only [sigmaVal]; ring
  constructor
  · intro h
    have hv := congrArg NEll.val h
    rw [val_circ] at hv
    rw [hid, hv, sub_self]
  · intro h
    apply ext
    rw [val_circ]
    rw [hid] at h
    exact sub_eq_zero.mp h

theorem isCircIdempotent_zero {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)] :
    IsCircIdempotent n (⟨0⟩ : NEll n R) :=
  (isCircIdempotent_iff ⟨0⟩).mpr (zero_mul _)

theorem inv_natCast_isCircIdempotent {n : ℕ} {R : Type*} [CommRing R] [Fact (2 ≤ n)]
    {z : R} (hz : ((n + 1 : ℕ) : R) * z = 1) :
    IsCircIdempotent n (⟨z⟩ : NEll n R) :=
  (isCircIdempotent_iff ⟨z⟩).mpr (by rw [inv_natCast_sigmaVal hz, mul_zero])

theorem isCircIdempotent_of_domain {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [Fact (2 ≤ n)]
    {a : NEll n R} (ha : IsCircIdempotent n a) :
    a.val = 0 ∨ ((n + 1 : ℕ) : R) * a.val = 1 := by
  rw [isCircIdempotent_iff, mul_eq_zero] at ha
  rcases ha with h0 | hsig
  · exact Or.inl h0
  · right
    simp only [sigmaVal] at hsig
    exact (sub_eq_zero.mp hsig).symm

end ArithmeticR

end NEll

end Papers.arxiv_2605_16974
