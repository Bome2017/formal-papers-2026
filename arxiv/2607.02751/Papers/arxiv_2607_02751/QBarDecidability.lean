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

public import Papers.arxiv_2607_02751.RawSkewArith
public import Papers.arxiv_2607_02751.TsenSplitting
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable

/-!
# Decidability of Complete Factorization over `ℚ̄(t)` in the Exact Algebraic Model

This module formalizes **Theorem 12.2** (`thm:qbardec`, `main.tex:1415–1460`): in the standard
exact algebraic model over `ℚ̄` (where inputs are given over an explicit finite extension
`E₀ = ℚ[Y] / (P₀) ⊂ ℚ̄` represented by a primitive element, and outputs are returned over a
finite extension `E = ℚ[Y] / (P)` containing `E₀`), complete factorization in `ℚ̄(t)[x; σ]` is
Turing-decidable.

## Main definitions

- `QBarInput`, `RawIrredData`, `RawFactorCert`, `QBarWitness`, `QBarOutput`: concrete
  non-dependent `Primcodable` types for the exact algebraic model over `ℚ̄`.
- `rawFactorCertCheck`, `qbarFactorCheck`, `isValidQBarInput`, `qbarSearchPred`: computable
  zero-inversion certificate verifier combining skew multiplication, central embedding, and
  `rawAbsIrredCheck`.
- `algFactorQBar`: total computable complete-factorization algorithm over `ℚ̄(t)[x; σ]` via
  `searchWitness`.

## Main results

- `comp_algFactorQBar`: Turing computability of `algFactorQBar`.
- `thm_qbardec`: **Theorem 12.2** (`thm:qbardec`, `main.tex:1415–1421`) — `algFactorQBar` is a
  total computable algorithm that, on every valid exact-algebraic-model input `(P₀, ω₀, f₀)`
  over `E₀ = ℚ[Y]/(P₀) ⊂ ℚ̄`, returns a finite extension `E = ℚ[Y]/(P)` containing `E₀` and a
  complete monic irreducible factorization of `f₀` in `ℚ̄(t)[x; σ]`.
-/

namespace Papers.arxiv_2607_02751

public section

section QBarDecidabilitySection

open Polynomial TauCeti

/-- Input in the exact algebraic model over `ℚ̄`: `(P₀, ω₀, f₀)` specifying an explicit finite
extension `E₀ = ℚ[Y]/(P₀)`, a primitive `m`-th root of unity `ω₀ ∈ E₀`, and a monic skew
polynomial `f₀ ∈ E₀(t)[x; σ]`. -/
abbrev QBarInput := RawAlgElem × RawAlgElem × RawAlgSkew

/-- Irreducibility certificate data `(s, π, u, D₀, ψ, roots)` for a monic factor `h ≠ x` of
`x`-degree `s ≥ 1` with irreducible monic bound `π ≠ χ` of `χ`-degree `s`. -/
abbrev RawIrredData :=
  ℕ × RawAlgCentral × RawAlgSkew × RawAlgPoly × RawAlgBivar × List (List RawAlgElem)

/-- Certificate for one irreducible factor: `none` certifies `h = x`; `some data` certifies
an irreducible-bound factor via **Theorem 12.1** (`thm_qbarsplit`) and `rawAbsIrredCheck`. -/
abbrev RawFactorCert := Option RawIrredData

/-- Complete search witness `(P, emb_y, pairs)` where `pairs` lists each factor `h` together
with its irreducibility certificate. -/
abbrev QBarWitness := RawAlgElem × RawAlgElem × List (RawAlgSkew × RawFactorCert)

/-- Algorithm output `(P, emb_y, hs)` specifying the extension `E = ℚ[Y]/(P)`, the image
`emb_y ∈ E` of the primitive element of `E₀`, and the list `hs` of monic irreducible factors. -/
abbrev QBarOutput := RawAlgElem × RawAlgElem × List RawAlgSkew

/-! ### Computable Verifier for Exact-Algebraic-Model Factorizations -/

/-- Verify that the scaling relation `ψ_j(T) * d_j(T) = D₀(T)^{s - j} * n_j(T)` holds for all
`j < s` in `(ℚ[Y]/(P))[T]`. -/
noncomputable def rawBivarScaleCheck (P : RawAlgElem) (s : ℕ) (π : RawAlgCentral)
    (D0 : RawAlgPoly) (ψ : RawAlgBivar) : Bool :=
  (List.range s).all fun j =>
    rawPolyEqb P
      (rawPolyMul P (ψ.getD j []) (π.getD j rawRfZero).2)
      (rawPolyMul P (rawPolyPow P D0 (s - j)) (π.getD j rawRfZero).1)

/-- Verify a non-`x` irreducibility certificate `(s, π, u, D₀, ψ, roots)` for `h ∈ E(t)[x; σ]`. -/
noncomputable def rawIrredDataCheck (P : RawAlgElem) (m : ℕ) (ω_E : RawAlgElem)
    (h : RawAlgSkew) (d : RawIrredData) : Bool :=
  let s := d.1
  let π := d.2.1
  let u := d.2.2.1
  let D0 := d.2.2.2.1
  let ψ := d.2.2.2.2.1
  let roots := d.2.2.2.2.2
  decide (1 ≤ s) &&
  rawSkewIsMonicOfDeg P h s &&
  rawSkewValid P u &&
  rawSkewIsMonicOfDeg P π s &&
  !(rawPolyIsZero P (π.getD 0 rawRfZero).1) &&
  rawSkewEqb P (rawSkewMul P ω_E u h) (rawCentralEmbed m π) &&
  (if s == 1 then true
   else !(rawPolyIsZero P D0) && rawAbsIrredCheck P ψ s roots && rawBivarScaleCheck P s π D0 ψ)

/-- Verify a factor certificate (`none` for `x`, `some data` for an irreducible-bound factor). -/
noncomputable def rawFactorCertCheck (P : RawAlgElem) (m : ℕ) (ω_E : RawAlgElem)
    (hc : RawAlgSkew × RawFactorCert) : Bool :=
  match hc.2 with
  | none => rawSkewIsX P hc.1
  | some data => rawIrredDataCheck P m ω_E hc.1 data

/-- Verify a complete witness `(P, emb_y, pairs)` for input `(P₀, ω₀, f₀)`. -/
noncomputable def qbarFactorCheck (m : ℕ) (inp : QBarInput) (w : QBarWitness) : Bool :=
  let P₀ := inp.1
  let ω₀ := inp.2.1
  let f₀ := inp.2.2
  let P := w.1
  let emb_y := w.2.1
  let pairs := w.2.2
  let ω_E := rawAlgEvalRatPoly P ω₀ emb_y
  let hs := pairs.map Prod.fst
  polyIsMonic effectiveRat P &&
  isIrredRatPoly P &&
  rawAlgEqb P (rawAlgEvalRatPoly P P₀ emb_y) rawAlgZero &&
  rawSkewEqb P (rawSkewProd P ω_E hs) (rawSkewMapElem P emb_y f₀) &&
  pairs.all (rawFactorCertCheck P m ω_E)

/-- Computable check that `inp = (P₀, ω₀, f₀)` is a valid input in the exact algebraic model
over `ℚ̄` (`P₀` monic irreducible, `ω₀` a primitive `m`-th root of unity, `f₀` valid & monic). -/
noncomputable def isValidQBarInput (m : ℕ) (inp : QBarInput) : Bool :=
  let P₀ := inp.1
  let ω₀ := inp.2.1
  let f₀ := inp.2.2
  polyIsMonic effectiveRat P₀ &&
  isIrredRatPoly P₀ &&
  rawAlgEqb P₀ (rawAlgPow P₀ ω₀ m) rawAlgOne &&
  (List.range m).all (fun k =>
    if k == 0 then true else !(rawAlgEqb P₀ (rawAlgPow P₀ ω₀ k) rawAlgOne)) &&
  rawSkewValid P₀ f₀ &&
  (List.range (f₀.length + 1)).any (rawSkewIsMonicOfDeg P₀ f₀)

/-- Totalized search predicate for `searchWitness`. -/
noncomputable def qbarSearchPred (m : ℕ) (inp : QBarInput) (w : QBarWitness) : Bool :=
  if isValidQBarInput m inp then qbarFactorCheck m inp w else true

/-! ### Algebraic Helpers: Embeddings, Primitive Roots, and Soundness -/

/-- Helper avoiding `Algebra ℚ` diamond when `Fact (Irreducible P)` is in scope. -/
private theorem aeval_algHom_root {k : Type*} [Field k] [Algebra ℚ k]
    {P : ℚ[X]} (ι : AdjoinRoot P →ₐ[ℚ] k) (q : ℚ[X]) :
    Polynomial.aeval (ι (AdjoinRoot.root P)) q = ι (AdjoinRoot.mk P q) := by
  rw [Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq]

/-- Convert a `ℚ`-algebra homomorphism from `AdjoinRoot P` (whose `Algebra ℚ` instance may come
from `DivisionRing.toRatAlgebra`) to the canonical `AdjoinRoot.instAlgebra` instance. -/
private noncomputable def algHomToStandard {P : ℚ[X]} [Fact (Irreducible P)]
    {k : Type*} [Field k] [Algebra ℚ k]
    (f : @AlgHom ℚ (AdjoinRoot P) k _ _ _ DivisionRing.toRatAlgebra _) :
    @AlgHom ℚ (AdjoinRoot P) k _ _ _ (AdjoinRoot.instAlgebra P) _ :=
  @AlgHom.mk ℚ (AdjoinRoot P) k _ _ _ (AdjoinRoot.instAlgebra P) _ f.toRingHom fun q => by
    have h1 : (AdjoinRoot.of P) q = (q : AdjoinRoot P) := map_ratCast (AdjoinRoot.of P) q
    change f.toRingHom ((AdjoinRoot.of P) q) = algebraMap ℚ k q
    rw [h1, map_ratCast]
    simp

/-- Existence of a canonical `ℚ`-embedding `AdjoinRoot P →ₐ[ℚ] ℚ̄` without `Fact` in scope. -/
private theorem exists_qbar_embedding_of_irred {P : ℚ[X]} (hP : Irreducible P) :
    Nonempty (AdjoinRoot P →ₐ[ℚ] AlgebraicClosure ℚ) := by
  have : Fact (Irreducible P) := ⟨hP⟩
  have halg : Algebra.IsAlgebraic ℚ (AdjoinRoot P) := Algebra.IsAlgebraic.of_finite ℚ _
  exact ⟨algHomToStandard IsAlgClosed.lift⟩

/-- Any `ℚ`-embedding `ι₀ : AdjoinRoot P₀ →ₐ[ℚ] ℚ̄` extends along any `ℚ`-algebra homomorphism
`φ : AdjoinRoot P₀ →ₐ[ℚ] AdjoinRoot P` (for irreducible `P₀, P ∈ ℚ[Y]`). -/
theorem exists_lift_embedding_qbar {P₀ P : ℚ[X]}
    (hP₀ : Irreducible P₀) (hP : Irreducible P)
    (φ : AdjoinRoot P₀ →ₐ[ℚ] AdjoinRoot P)
    (ι₀ : AdjoinRoot P₀ →ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ ι : AdjoinRoot P →ₐ[ℚ] AlgebraicClosure ℚ, ι.comp φ = ι₀ := by
  have : Fact (Irreducible P₀) := ⟨hP₀⟩
  have : Fact (Irreducible P) := ⟨hP⟩
  let _ : Algebra (AdjoinRoot P₀) (AdjoinRoot P) := φ.toRingHom.toAlgebra
  let _ : Algebra (AdjoinRoot P₀) (AlgebraicClosure ℚ) := ι₀.toRingHom.toAlgebra
  have hfinQ : FiniteDimensional ℚ (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have halgP : Algebra.IsAlgebraic (AdjoinRoot P₀) (AdjoinRoot P) := by
    refine ⟨fun x => ?_⟩
    have hint : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    exact (hint.tower_top (R := ℚ) (A := AdjoinRoot P₀)).isAlgebraic
  let ψ : AdjoinRoot P →ₐ[AdjoinRoot P₀] AlgebraicClosure ℚ := IsAlgClosed.lift
  refine ⟨{
    toRingHom := ψ.toRingHom
    commutes' := fun q => by
      have h1 : ψ (φ (algebraMap ℚ (AdjoinRoot P₀) q)) =
          ι₀ (algebraMap ℚ (AdjoinRoot P₀) q) := ψ.commutes (algebraMap ℚ (AdjoinRoot P₀) q)
      have hφq : φ (algebraMap ℚ (AdjoinRoot P₀) q) = algebraMap ℚ (AdjoinRoot P) q := by
        have hcast : (algebraMap ℚ (AdjoinRoot P₀)) q = (q : AdjoinRoot P₀) :=
          map_ratCast (algebraMap ℚ (AdjoinRoot P₀)) q
        rw [hcast, map_ratCast]
        exact (map_ratCast (algebraMap ℚ (AdjoinRoot P)) q).symm
      have hιq : ι₀ (algebraMap ℚ (AdjoinRoot P₀) q) = algebraMap ℚ (AlgebraicClosure ℚ) q := by
        have hcast : (algebraMap ℚ (AdjoinRoot P₀)) q = (q : AdjoinRoot P₀) :=
          map_ratCast (algebraMap ℚ (AdjoinRoot P₀)) q
        rw [hcast, map_ratCast]
        exact (map_ratCast (algebraMap ℚ (AlgebraicClosure ℚ)) q).symm
      rw [hφq, hιq] at h1
      exact h1 }, ?_⟩
  apply AlgHom.ext
  intro x
  exact ψ.commutes x

/-- Build `φ : AdjoinRoot P₀ →ₐ[ℚ] AdjoinRoot P` from `emb_y` satisfying `P₀(emb_y) ≡ 0 (mod P)`. -/
noncomputable def mkAdjoinRootHom {P₀ P emb_y : RawAlgElem}
    (hP : Irreducible (polyVal effectiveRat P))
    (hroot : rawAlgEqb P (rawAlgEvalRatPoly P P₀ emb_y) rawAlgZero = true) :
    AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] AdjoinRoot (polyVal effectiveRat P) :=
  AdjoinRoot.liftAlgHom (polyVal effectiveRat P₀) (Algebra.ofId ℚ _)
    (AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat emb_y)) <| by
      let ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] AlgebraicClosure ℚ :=
        (exists_qbar_embedding_of_irred hP).some
      have h1 := (rawAlgEqb_iff hP ι _ _).mp hroot
      rw [rawAlgVal_evalRatPoly hP.ne_zero, rawAlgVal_zero, rawAlgVal_eq] at h1
      have h2 : ι (Polynomial.eval₂ (Algebra.ofId ℚ (AdjoinRoot (polyVal effectiveRat P)))
          (AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat emb_y))
          (polyVal effectiveRat P₀)) = ι 0 := by
        rw [map_zero, ← h1]
        exact (Polynomial.aeval_algHom_apply ι
          (AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat emb_y))
          (polyVal effectiveRat P₀)).symm
      have : Fact (Irreducible (polyVal effectiveRat P)) := ⟨hP⟩
      exact ι.toRingHom.injective h2

theorem mkAdjoinRootHom_root {P₀ P emb_y : RawAlgElem}
    (hP : Irreducible (polyVal effectiveRat P))
    (hroot : rawAlgEqb P (rawAlgEvalRatPoly P P₀ emb_y) rawAlgZero = true) :
    mkAdjoinRootHom hP hroot (AdjoinRoot.root (polyVal effectiveRat P₀)) =
      AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat emb_y) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem isPrimitiveRoot_iff_pow_check {k : Type*} [Field k] {ω : k} {m : ℕ} (hm : 0 < m) :
    IsPrimitiveRoot ω m ↔ ω ^ m = 1 ∧ ∀ j, 0 < j → j < m → ω ^ j ≠ 1 := by
  constructor
  · intro hω
    refine ⟨hω.pow_eq_one, fun j hj0 hjm h1 => ?_⟩
    have hdvd : m ∣ j := hω.dvd_of_pow_eq_one j h1
    have hle := Nat.le_of_dvd hj0 hdvd
    omega
  · rintro ⟨hm1, hne⟩
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨hm1, fun l hl => ?_⟩
    have hmod_pow : ω ^ (l % m) = 1 := by
      have hdiv := Nat.div_add_mod l m
      have h1 : ω ^ (m * (l / m) + l % m) = 1 := by rwa [hdiv]
      rw [pow_add, pow_mul, hm1, one_pow, one_mul] at h1
      exact h1
    have hr0 : l % m = 0 := by
      by_contra hpos
      exact hne (l % m) (Nat.pos_of_ne_zero hpos) (Nat.mod_lt l hm) hmod_pow
    exact Nat.dvd_of_mod_eq_zero hr0

private noncomputable def polyMapRingEquiv {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    R[X] ≃+* S[X] where
  toFun := Polynomial.map e.toRingHom
  invFun := Polynomial.map e.symm.toRingHom
  left_inv p := by simp [Polynomial.map_map]
  right_inv p := by simp [Polynomial.map_map]
  map_mul' _ _ := Polynomial.map_mul e.toRingHom
  map_add' _ _ := Polynomial.map_add e.toRingHom

private theorem coeff_comp_C_mul_X {F : Type*} [Field F] (Q : F[X]) (c : F) (j : ℕ) :
    (Q.comp (Polynomial.C c * Polynomial.X)).coeff j = Q.coeff j * c ^ j := by
  induction Q using Polynomial.induction_on' with
  | add a b ha hb => simp [Polynomial.add_comp, ha, hb, add_mul]
  | monomial r a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hjr : j = r
    · subst hjr; simp
    · simp [hjr]

private theorem irreducible_monic_natDegree_one {F : Type*} [Field F] {p : F[X]}
    (hp : p.natDegree = 1) : Irreducible p :=
  Polynomial.irreducible_of_degree_eq_one (by
    rw [Polynomial.degree_eq_natDegree (fun hz => by simp [hz] at hp), hp]; rfl)

/-- Soundness of `rawFactorCertCheck` over any algebraically closed `ℚ`-field `k` (in particular
`k = AlgebraicClosure ℚ`). -/
theorem rawFactorCertCheck_sound {k : Type*} [Field k] [Algebra ℚ k] [IsAlgClosed k]
    {ω : k} {m : ℕ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P ω_E : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (hω_val : rawAlgVal ι ω_E = ω)
    {hc : RawAlgSkew × RawFactorCert}
    (hchk : rawFactorCertCheck P m ω_E hc = true) :
    rawSkewValid P hc.1 = true ∧
      IsMonic (rawSkewVal hω hm ι hc.1) ∧
      Irreducible (rawSkewVal hω hm ι hc.1) := by
  rcases hc with ⟨h, cert⟩
  cases cert with
  | none =>
    simp only [rawFactorCertCheck] at hchk
    obtain ⟨hval, hX⟩ := (rawSkewIsX_iff hω hm hP ι h).mp hchk
    refine ⟨hval, hX ▸ isMonic_X, hX ▸ irreducible_X⟩
  | some d =>
    simp only [rawFactorCertCheck, rawIrredDataCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases d with ⟨s, π, u, D0, ψ, roots⟩
    rcases hchk with ⟨⟨⟨⟨⟨⟨hs1, hhM_b⟩, hu_v⟩, hπM_b⟩, hπ0_ne_b⟩, heq_b⟩, hirr_b⟩
    obtain ⟨hh_v, hhM, hh_deg⟩ := (rawSkewIsMonicOfDeg_iff hω hm hP ι h s).mp hhM_b
    obtain ⟨hπ_v, hπM, hπ_deg⟩ := (rawCentralIsMonicOfDeg_iff hm hP ι π s).mp hπM_b
    refine ⟨hh_v, hhM, ?_⟩
    have hmul_eq : rawSkewVal hω hm ι u * rawSkewVal hω hm ι h =
        qpCentralEmbed hω hm (rawCentralVal hm ι π) := by
      have h1 := ((rawSkewEqb_iff hω hm hP ι _ _).mp heq_b).2.2
      rw [(rawSkewVal_mul hω hm hP ι hω_val hu_v hh_v).2,
        (rawSkewVal_centralEmbed hω hm hP ι hπ_v).2] at h1
      exact h1
    have hπ_ne_X : rawCentralVal hm ι π ≠ Polynomial.X := by
      intro hEq
      have h0 := congrArg (fun q : QuantumPlaneCenter k m => q.coeff 0) hEq
      rw [rawCentralVal_coeff hm, Polynomial.coeff_X_zero] at h0
      have hrf0 : rawRfVal ι (π.getD 0 rawRfZero) = 0 :=
        (centralBaseEquivRatFunc k hm).injective (by simpa using h0)
      have hd_ne := RatFunc.algebraMap_ne_zero
        ((rawRfValid_iff hP ι _).mp (rawSkewValid_getD hP ι hπ_v 0))
      rw [rawRfVal_eq, div_eq_zero_iff] at hrf0
      have hnum0 : rawPolyVal ι (π.getD 0 rawRfZero).1 = 0 :=
        RatFunc.algebraMap_injective k (by simpa using hrf0.resolve_right hd_ne)
      have htrue : rawPolyIsZero P (π.getD 0 rawRfZero).1 = true :=
        (rawPolyIsZero_iff hP ι _).mpr hnum0
      rw [Bool.not_eq_true', Bool.eq_false_iff] at hπ0_ne_b
      exact hπ0_ne_b htrue
    -- Prove `rawCentralVal hm ι π` is irreducible in `QuantumPlaneCenter k m`
    have hπ_irred : Irreducible (rawCentralVal hm ι π) := by
      by_cases hs_eq1 : s = 1
      · exact irreducible_monic_natDegree_one (hπ_deg.trans hs_eq1)
      · have hs_beq : (s == 1) = false := beq_false_of_ne hs_eq1
        simp only [hs_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hirr_b
        rcases hirr_b with ⟨⟨hD0_b, hψ_chk⟩, hscale_b⟩
        have hD0_ne : rawPolyVal ι D0 ≠ 0 := by
          intro hz
          have htrue := (rawPolyIsZero_iff hP ι D0).mpr hz
          simp [htrue] at hD0_b
        have hD0_rf_ne : algebraMap k[X] (RatFunc k) (rawPolyVal ι D0) ≠ 0 :=
          RatFunc.algebraMap_ne_zero hD0_ne
        obtain ⟨hψM, hψ_deg, hψ_irred⟩ := rawAbsIrredCheck_sound hP ι hψ_chk
        -- Map `rawCentralVal hm ι π` to `(RatFunc k)[X]` via `(centralBaseEquivRatFunc k hm).symm`
        let e : CentralBase k m ≃+* RatFunc k := (centralBaseEquivRatFunc k hm).symm.toRingEquiv
        let π_rf : (RatFunc k)[X] := (rawCentralVal hm ι π).map e.toRingHom
        have hπ_rf_coeff : ∀ j, π_rf.coeff j = rawRfVal ι (π.getD j rawRfZero) := fun j => by
          rw [Polynomial.coeff_map, rawCentralVal_coeff hm]
          exact (centralBaseEquivRatFunc k hm).symm_apply_apply _
        set D0_rf := algebraMap k[X] (RatFunc k) (rawPolyVal ι D0)
        set ψ_rf := (rawBivarVal ι ψ).map (algebraMap k[X] (RatFunc k))
        have hcomp_eq : ψ_rf.comp (Polynomial.C D0_rf * Polynomial.X) =
            Polynomial.C (D0_rf ^ s) * π_rf := by
          ext j
          rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_map, hπ_rf_coeff]
          by_cases hjs : j < s
          · rw [rawBivarScaleCheck, List.all_eq_true] at hscale_b
            have hsc := (rawPolyEqb_iff hP ι _ _).mp (hscale_b j (List.mem_range.mpr hjs))
            rw [rawPolyVal_mul hP.ne_zero, rawPolyVal_mul hP.ne_zero,
              rawPolyVal_pow hP.ne_zero] at hsc
            have hdj_ne : algebraMap k[X] (RatFunc k)
                (rawPolyVal ι (π.getD j rawRfZero).2) ≠ 0 :=
              RatFunc.algebraMap_ne_zero
                ((rawRfValid_iff hP ι _).mp (rawSkewValid_getD hP ι hπ_v j))
            have hsc_rf : algebraMap k[X] (RatFunc k) ((rawBivarVal ι ψ).coeff j) *
                algebraMap k[X] (RatFunc k) (rawPolyVal ι (π.getD j rawRfZero).2) =
                D0_rf ^ (s - j) *
                  algebraMap k[X] (RatFunc k) (rawPolyVal ι (π.getD j rawRfZero).1) := by
              rw [rawBivarVal_coeff, ← map_mul, hsc, map_mul, map_pow]
            have hdiv : algebraMap k[X] (RatFunc k) ((rawBivarVal ι ψ).coeff j) =
                D0_rf ^ (s - j) * rawRfVal ι (π.getD j rawRfZero) := by
              rw [rawRfVal_eq, ← mul_div_assoc, eq_div_iff hdj_ne]
              exact hsc_rf
            rw [hdiv]
            have hexp : s - j + j = s := by omega
            calc D0_rf ^ (s - j) * rawRfVal ι (π.getD j rawRfZero) * D0_rf ^ j
                = (D0_rf ^ (s - j) * D0_rf ^ j) * rawRfVal ι (π.getD j rawRfZero) := by ring
              _ = D0_rf ^ s * rawRfVal ι (π.getD j rawRfZero) := by rw [← pow_add, hexp]
          · by_cases hjeq : j = s
            · subst j
              have hψs : (rawBivarVal ι ψ).coeff s = 1 := by
                rw [← hψ_deg, ← Polynomial.leadingCoeff, hψM.leadingCoeff]
              have hπs : rawRfVal ι (π.getD s rawRfZero) = 1 := by
                have h1 : (rawCentralVal hm ι π).coeff s = 1 := by
                  rw [← hπ_deg, ← Polynomial.leadingCoeff, hπM.leadingCoeff]
                rw [rawCentralVal_coeff hm] at h1
                exact (centralBaseEquivRatFunc k hm).injective (by simpa using h1)
              rw [hψs, map_one, one_mul, hπs, mul_one]
            · have hgt : s < j := by omega
              have hψ0 : (rawBivarVal ι ψ).coeff j = 0 :=
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hπ0 : rawRfVal ι (π.getD j rawRfZero) = 0 := by
                have h1 : (rawCentralVal hm ι π).coeff j = 0 :=
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                rw [rawCentralVal_coeff hm] at h1
                exact (centralBaseEquivRatFunc k hm).injective (by simpa using h1)
              rw [hψ0, map_zero, zero_mul, hπ0, mul_zero]
        have hπ_rf_irred : Irreducible π_rf := by
          have h1 : Irreducible (ψ_rf.comp (Polynomial.C D0_rf * Polynomial.X)) :=
            (irreducible_comp_C_mul_X hD0_rf_ne ψ_rf).mpr hψ_irred
          rw [hcomp_eq] at h1
          have hu : IsUnit (Polynomial.C (D0_rf ^ s)) :=
            (isUnit_iff_ne_zero.mpr (pow_ne_zero s hD0_rf_ne)).map Polynomial.C
          have hassoc : Associated π_rf (Polynomial.C (D0_rf ^ s) * π_rf) :=
            ⟨hu.unit, mul_comm _ _⟩
          exact hassoc.irreducible_iff.mpr h1
        let ePoly : QuantumPlaneCenter k m ≃+* (RatFunc k)[X] := polyMapRingEquiv e
        have heq : ePoly (rawCentralVal hm ι π) = π_rf := rfl
        rw [← heq] at hπ_rf_irred
        exact ⟨fun hu => hπ_rf_irred.not_isUnit (hu.map ePoly.toMonoidHom), fun a b hab => by
          have hmul : ePoly (rawCentralVal hm ι π) = ePoly a * ePoly b := by rw [hab, map_mul]
          rcases hπ_rf_irred.isUnit_or_isUnit hmul with ha | hb
          · left; exact (ePoly.symm_apply_apply a) ▸ ha.map ePoly.symm.toMonoidHom
          · right; exact (ePoly.symm_apply_apply b) ▸ hb.map ePoly.symm.toMonoidHom⟩
    -- Identify `monicBound h = rawCentralVal hm ι π`
    have hmb_eq : monicBound (isCyclicFixed_dilationAut hω hm) (rawSkewVal hω hm ι h) =
        rawCentralVal hm ι π := by
      have hdvd : monicBound (isCyclicFixed_dilationAut hω hm) (rawSkewVal hω hm ι h) ∣
          rawCentralVal hm ι π :=
        monicBound_dvd_of_central_isRightDvd (isCyclicFixed_dilationAut hω hm) hhM.ne_zero
          (isRightDvd_iff.mpr ⟨rawSkewVal hω hm ι u, hmul_eq.symm⟩)
      have hnu :
          ¬ IsUnit (monicBound (isCyclicFixed_dilationAut hω hm) (rawSkewVal hω hm ι h)) := by
        intro hu
        have h1 := Polynomial.eq_of_monic_of_associated
          (monicBound_monic (isCyclicFixed_dilationAut hω hm) hhM.ne_zero) Polynomial.monic_one
          (associated_one_iff_isUnit.mpr hu)
        have h0 := (monicBound_eq_one_iff (isCyclicFixed_dilationAut hω hm) hhM.ne_zero).mp h1
        omega
      rcases hdvd with ⟨q, hq⟩
      have hqu : IsUnit q := (hπ_irred.isUnit_or_isUnit hq).resolve_left hnu
      exact Polynomial.eq_of_monic_of_associated
        (monicBound_monic (isCyclicFixed_dilationAut hω hm) hhM.ne_zero) hπM ⟨hqu.unit, hq.symm⟩
    -- Conclude irreducibility by **Theorem 12.1** (`thm_qbarsplit_general`)!
    exact (thm_qbarsplit_general.{_, 0} hω hm hhM hmb_eq hπ_irred hπ_ne_X).2.2.2.2.2.mpr
      (hh_deg.trans hπ_deg.symm)

/-! ### Completeness: Existence of a Certified Witness in `ℚ̄` -/

private theorem irreducible_dichotomy_qbar {ω : AlgebraicClosure ℚ} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {h : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm}
    (hM : IsMonic h) (hirr : Irreducible h) :
    h = (OreExtension.X : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm) ∨
      (Irreducible (monicBound (isCyclicFixed_dilationAut hω hm) h) ∧
        monicBound (isCyclicFixed_dilationAut hω hm) h ≠ Polynomial.X) := by
  obtain ⟨hprod, hall⟩ := prop_centralcorrect hω hm hM
  have hmem_deg : ∀ g ∈ algCentral hω hm h, 0 < degX g := fun g hg => by
    rcases hall g hg with rfl | ⟨hgM, hg_irr, _⟩
    · simp [degX_X]
    · exact degX_pos_of_irreducible_monicBound (isCyclicFixed_dilationAut hω hm) hgM.ne_zero
        rfl hg_irr
  have hmem_nu : ∀ g ∈ algCentral hω hm h, ¬ IsUnit g := fun g hg hu => by
    have := (isUnit_iff_degX_eq_zero.mp hu).2
    have := hmem_deg g hg
    omega
  cases hlist : algCentral hω hm h with
  | nil =>
    rw [hlist, List.prod_nil] at hprod
    exact absurd (hprod ▸ isUnit_one) hirr.not_isUnit
  | cons g t =>
    cases t with
    | nil =>
      rw [hlist, List.prod_singleton] at hprod
      subst hprod
      rcases hall g (hlist ▸ List.mem_cons_self) with rfl | ⟨_, h1, h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h2⟩
    | cons g₂ t₂ =>
      rw [hlist, List.prod_cons] at hprod
      have hg_nu := hmem_nu g (hlist ▸ List.mem_cons_self)
      have ht_nu : ¬ IsUnit (g₂ :: t₂).prod := fun hu => by
        have hpos : 0 < degX (g₂ :: t₂).prod := by
          have hprod_ne : ∀ l : List (QuantumPlaneRing (AlgebraicClosure ℚ) hω hm),
              (∀ x ∈ l, x ≠ 0) → l.prod ≠ 0 := fun l hl => by
            induction l with
            | nil => simp
            | cons a as ih =>
              rw [List.prod_cons]
              have := skewRing_isDomain (dilationAutOverBase hω hm)
              exact mul_ne_zero (hl a List.mem_cons_self)
                (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
          have hne_all : ∀ x ∈ (g₂ :: t₂), x ≠ 0 := fun x hx => by
            have := hmem_deg x (hlist ▸ List.mem_cons_of_mem _ hx)
            intro hz; rw [hz, degX_zero] at this; omega
          have hgt2 : degX g₂ > 0 := hmem_deg g₂ (hlist ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rw [List.prod_cons, degX_mul (hne_all g₂ List.mem_cons_self)
            (hprod_ne t₂ fun x hx => hne_all x (List.mem_cons_of_mem _ hx))]
          omega
        have := (isUnit_iff_degX_eq_zero.mp hu).2
        omega
      rcases hirr.isUnit_or_isUnit hprod.symm with hgu | htu
      · exact absurd hgu hg_nu
      · exact absurd htu ht_nu

/-- Finite set of all `k`-coefficients of a polynomial `p ∈ k[X]`. -/
private noncomputable def finsetOfPoly {k : Type*} [Field k] (p : k[X]) : Finset k :=
  classical_finset_of_poly p
where
  classical_finset_of_poly (p : k[X]) : Finset k := by
    classical
    exact (Finset.range (p.natDegree + 1)).image (fun i => p.coeff i)

private theorem mem_finsetOfPoly_coeff {k : Type*} [Field k] (p : k[X]) (i : ℕ)
    (hi : i < p.natDegree + 1) : p.coeff i ∈ finsetOfPoly p := by
  classical
  unfold finsetOfPoly finsetOfPoly.classical_finset_of_poly
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩

/-- Pull back a polynomial `p ∈ k[X]` whose coefficients lie in the image of `rawAlgVal ι`. -/
private theorem exists_rawPoly_of_subset {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    {p : k[X]} (hp : ∀ x ∈ finsetOfPoly p, ∃ c : RawAlgElem, rawAlgVal ι c = x) :
    ∃ code : RawAlgPoly, rawPolyVal ι code = p := by
  have hex : ∀ i : ℕ, ∃ c : RawAlgElem, rawAlgVal ι c = p.coeff i := fun i => by
    by_cases hi : i < p.natDegree + 1
    · exact hp (p.coeff i) (mem_finsetOfPoly_coeff p i hi)
    · exact ⟨rawAlgZero, by
        rw [rawAlgVal_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
  choose f hf using hex
  refine ⟨(List.range (p.natDegree + 1)).map f, ?_⟩
  ext i
  rw [rawPolyVal_coeff]
  by_cases hi : i < p.natDegree + 1
  · rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range, hf]
  · rw [list_getD_of_le _ _ (by simp; omega), rawAlgVal_zero]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Given any finite set `S ⊂ ℚ̄`, there exists a monic irreducible `P ∈ ℚ[Y]` and a `ℚ`-embedding
`ι : AdjoinRoot (polyVal P) →ₐ[ℚ] ℚ̄` whose `rawAlgVal`-image contains every element of `S`. -/
private theorem exists_primitive_extension_covering (S : Finset (AlgebraicClosure ℚ)) :
    ∃ P : RawAlgElem, (polyVal effectiveRat P).Monic ∧
      Irreducible (polyVal effectiveRat P) ∧
      ∃ ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] AlgebraicClosure ℚ,
        ∀ x ∈ S, ∃ c : RawAlgElem, rawAlgVal ι c = x := by
  let F : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    IntermediateField.adjoin ℚ (S : Set (AlgebraicClosure ℚ))
  have hfinF : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨α, hα_prim⟩ := Field.exists_primitive_element ℚ F
  let P_poly : ℚ[X] := minpoly ℚ (α : AlgebraicClosure ℚ)
  have hα_int : IsIntegral ℚ (α : AlgebraicClosure ℚ) := Algebra.IsIntegral.isIntegral _
  have hPM : P_poly.Monic := minpoly.monic hα_int
  have hPirr : Irreducible P_poly := minpoly.irreducible hα_int
  obtain ⟨P, hP_eq⟩ := polySurj effectiveRat P_poly
  have hPM' : (polyVal effectiveRat P).Monic := hP_eq ▸ hPM
  have hPirr' : Irreducible (polyVal effectiveRat P) := hP_eq ▸ hPirr
  have : Fact (Irreducible (polyVal effectiveRat P)) := ⟨hPirr'⟩
  have hα_rootF : Polynomial.aeval α (polyVal effectiveRat P) = 0 := by
    apply Subtype.ext
    have hcomp : ((Polynomial.aeval α (polyVal effectiveRat P) : F) : AlgebraicClosure ℚ) =
        Polynomial.aeval (α : AlgebraicClosure ℚ) (polyVal effectiveRat P) :=
      (Polynomial.aeval_algHom_apply F.val α (polyVal effectiveRat P)).symm
    rw [hcomp, hP_eq, minpoly.aeval]; rfl
  let φ : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] F :=
    AdjoinRoot.liftAlgHom (polyVal effectiveRat P) (Algebra.ofId ℚ F) α hα_rootF
  have hφ_surj : Function.Surjective φ := by
    have htop : φ.fieldRange = ⊤ := by
      rw [eq_top_iff, ← hα_prim, IntermediateField.adjoin_le_iff]
      rintro y rfl
      exact ⟨AdjoinRoot.root (polyVal effectiveRat P), AdjoinRoot.liftAlgHom_root _ _ _ _⟩
    intro y
    have hy : y ∈ φ.fieldRange := htop.symm ▸ IntermediateField.mem_top
    exact hy
  let ι : @AlgHom ℚ (AdjoinRoot (polyVal effectiveRat P)) (AlgebraicClosure ℚ) _ _ _
      (AdjoinRoot.instAlgebra (polyVal effectiveRat P)) _ :=
    algHomToStandard (F.val.comp φ)
  refine ⟨P, hPM', hPirr', ι, fun x hx => ?_⟩
  have hxF : x ∈ F := IntermediateField.subset_adjoin _ _ hx
  obtain ⟨z, hz⟩ := hφ_surj ⟨x, hxF⟩
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨c, hc⟩ := polySurj effectiveRat q
  refine ⟨c, ?_⟩
  rw [rawAlgVal_eq]
  change F.val (φ (AdjoinRoot.mk (polyVal effectiveRat P) (polyVal effectiveRat c))) = x
  rw [hc, hq, hz]
  rfl

/-- Collect the coefficients of a single factor's certificate data in `ℚ̄` so we can pull back
everything over one common primitive extension. -/
private structure QBarFactorPlan {ω : AlgebraicClosure ℚ} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (h : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm) where
  isX : Bool
  h_isX : isX = true → h = OreExtension.X
  s : ℕ
  π : QuantumPlaneCenter (AlgebraicClosure ℚ) m
  u : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm
  D0 : (AlgebraicClosure ℚ)[X]
  ψ : (AlgebraicClosure ℚ)[X][X]
  roots : ℕ → List (AlgebraicClosure ℚ)
  hs_pos : isX = false → 1 ≤ s
  hdeg_h : isX = false → degX h = s
  hπM : isX = false → π.Monic
  hπ_deg : isX = false → π.natDegree = s
  hπ_irred : isX = false → Irreducible π
  hπ_ne_X : isX = false → π ≠ Polynomial.X
  hπ0_ne : isX = false → π.coeff 0 ≠ 0
  hu_eq : isX = false → u * h = qpCentralEmbed hω hm π
  hD0_ne : isX = false → 2 ≤ s → D0 ≠ 0
  hψM : isX = false → 2 ≤ s → ψ.Monic
  hψ_deg : isX = false → 2 ≤ s → ψ.natDegree = s
  hψ_irred : isX = false → 2 ≤ s →
    Irreducible (ψ.map (algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ))))
  hψ_scale : isX = false → 2 ≤ s → ∀ j < s,
    let r := (centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm (π.coeff j)
    ψ.coeff j * r.denom = D0 ^ (s - j) * r.num
  hψ_roots : isX = false → 2 ≤ s → ∀ k : ℕ,
    ψ.map (Polynomial.evalRingHom (k : AlgebraicClosure ℚ)) =
      ((roots k).map fun α => Polynomial.X - Polynomial.C α).prod

private theorem exists_qbarFactorPlan {ω : AlgebraicClosure ℚ} {m : ℕ}
    (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {h : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm}
    (hM : IsMonic h) (hirr : Irreducible h) :
    Nonempty (QBarFactorPlan hω hm h) := by
  classical
  rcases irreducible_dichotomy_qbar hω hm hM hirr with rfl | ⟨hπ_irred, hπ_ne_X⟩
  · exact ⟨{
      isX := true, h_isX := fun _ => rfl, s := 0, π := 0, u := 0, D0 := 1, ψ := 0,
      roots := fun _ => [],
      hs_pos := fun h => absurd h (by decide), hdeg_h := fun h => absurd h (by decide),
      hπM := fun h => absurd h (by decide), hπ_deg := fun h => absurd h (by decide),
      hπ_irred := fun h => absurd h (by decide), hπ_ne_X := fun h => absurd h (by decide),
      hπ0_ne := fun h => absurd h (by decide), hu_eq := fun h => absurd h (by decide),
      hD0_ne := fun h => absurd h (by decide), hψM := fun h => absurd h (by decide),
      hψ_deg := fun h => absurd h (by decide), hψ_irred := fun h => absurd h (by decide),
      hψ_scale := fun h => absurd h (by decide), hψ_roots := fun h => absurd h (by decide) }⟩
  · set π := monicBound (isCyclicFixed_dilationAut hω hm) h
    have hπM : π.Monic := monicBound_monic (isCyclicFixed_dilationAut hω hm) hM.ne_zero
    have hdeg_h : degX h = π.natDegree :=
      (thm_qbarsplit.{0} hω hm hM rfl hπ_irred hπ_ne_X).2.2.2.2.2.mp hirr
    have hs_pos : 1 ≤ π.natDegree := by
      have := degX_pos_of_irreducible_monicBound (isCyclicFixed_dilationAut hω hm) hM.ne_zero
        rfl hπ_irred
      omega
    have hπ0_ne : π.coeff 0 ≠ 0 := by
      intro h0
      have hXdvd : Polynomial.X ∣ π := Polynomial.X_dvd_iff.mpr h0
      exact (not_X_dvd_iff_ne_X_of_monic_irreducible hπM hπ_irred).mpr hπ_ne_X hXdvd
    obtain ⟨u, hu⟩ := isRightDvd_iff.mp (monicBound_isRightDvd (isCyclicFixed_dilationAut hω hm) h)
    set s := π.natDegree
    let rOf : ℕ → RatFunc (AlgebraicClosure ℚ) := fun j =>
      (centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm (π.coeff j)
    let D0 : (AlgebraicClosure ℚ)[X] := ∏ j ∈ Finset.range s, (rOf j).denom
    have hD0_ne : D0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero _
    have hdiv_D0 : ∀ j < s, (rOf j).denom ∣ D0 := fun j hj =>
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
    let qOf : ℕ → (AlgebraicClosure ℚ)[X] := fun j =>
      if hj : j < s then (hdiv_D0 j hj).choose else 0
    have hqOf_spec : ∀ j < s, D0 = (rOf j).denom * qOf j := fun j hj => by
      simp only [qOf, hj, ↓reduceDIte]
      exact (hdiv_D0 j hj).choose_spec
    let ψ : (AlgebraicClosure ℚ)[X][X] :=
      Polynomial.X ^ s + ∑ j ∈ Finset.range s,
        Polynomial.C (D0 ^ (s - 1 - j) * qOf j * (rOf j).num) * Polynomial.X ^ j
    have hψ_coeff : ∀ j, ψ.coeff j =
        if j < s then D0 ^ (s - 1 - j) * qOf j * (rOf j).num
        else if j = s then 1 else 0 := fun j => by
      dsimp only [ψ]
      rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, ← Polynomial.lcoeff_apply, map_sum]
      have hterm : ∀ i ∈ Finset.range s,
          (Polynomial.lcoeff _ j)
            (Polynomial.C (D0 ^ (s - 1 - i) * qOf i * (rOf i).num) * Polynomial.X ^ i) =
          if j = i then D0 ^ (s - 1 - i) * qOf i * (rOf i).num else 0 := fun i _ => by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      by_cases hjs : j < s
      · have hne : ¬ j = s := by omega
        simp [hjs, hne]
      · by_cases hjeq : j = s
        · subst j; simp
        · simp [hjs, hjeq]
    have hψ_deg : ψ.natDegree = s := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        have h1 : ¬ j < s := by omega
        have h2 : j ≠ s := by omega
        simp [hψ_coeff, h1, h2]
      · exact Polynomial.le_natDegree_of_ne_zero (by
          simp [hψ_coeff])
    have hψM : ψ.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hψ_deg]
      simp [hψ_coeff]
    have hψ_scale : ∀ j < s, ψ.coeff j * (rOf j).denom = D0 ^ (s - j) * (rOf j).num := by
      intro j hj
      simp only [hψ_coeff, hj, ↓reduceIte]
      have h1 : D0 ^ (s - 1 - j) * qOf j * (rOf j).num * (rOf j).denom =
          D0 ^ (s - 1 - j) * ((rOf j).denom * qOf j) * (rOf j).num := by ring
      rw [h1, ← hqOf_spec j hj, ← pow_succ, show s - 1 - j + 1 = s - j by omega]
    have hψ_irred : Irreducible
        (ψ.map (algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)))) := by
      let e : CentralBase (AlgebraicClosure ℚ) m ≃+* RatFunc (AlgebraicClosure ℚ) :=
        (centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm.toRingEquiv
      let ePoly : QuantumPlaneCenter (AlgebraicClosure ℚ) m ≃+*
          (RatFunc (AlgebraicClosure ℚ))[X] := polyMapRingEquiv e
      let π_rf : (RatFunc (AlgebraicClosure ℚ))[X] := π.map e.toRingHom
      have hπ_rf_irred : Irreducible π_rf := by
        change Irreducible (ePoly π)
        exact ⟨fun hu => hπ_irred.not_isUnit
            ((ePoly.symm_apply_apply π) ▸ hu.map ePoly.symm.toMonoidHom),
          fun a b hab => by
            have hmul : π = ePoly.symm a * ePoly.symm b := by
              rw [← map_mul, ← hab, ePoly.symm_apply_apply]
            rcases hπ_irred.isUnit_or_isUnit hmul with ha | hb
            · left; exact (ePoly.apply_symm_apply a) ▸ ha.map ePoly.toMonoidHom
            · right; exact (ePoly.apply_symm_apply b) ▸ hb.map ePoly.toMonoidHom⟩
      set D0_rf := algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) D0
      have hD0_rf_ne : D0_rf ≠ 0 := RatFunc.algebraMap_ne_zero hD0_ne
      set ψ_rf := ψ.map (algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)))
      have hcomp_eq : ψ_rf.comp (Polynomial.C D0_rf * Polynomial.X) =
          Polynomial.C (D0_rf ^ s) * π_rf := by
        ext j
        rw [coeff_comp_C_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
        change algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (ψ.coeff j) *
            D0_rf ^ j = D0_rf ^ s * rOf j
        by_cases hjs : j < s
        · have hdj_ne : algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ))
              (rOf j).denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
          have hsc : algebraMap (AlgebraicClosure ℚ)[X] (RatFunc (AlgebraicClosure ℚ)) (ψ.coeff j) =
              D0_rf ^ (s - j) * rOf j := by
            rw [← RatFunc.num_div_denom (rOf j), ← mul_div_assoc, eq_div_iff hdj_ne, ← map_mul,
              hψ_scale j hjs, map_mul, map_pow]
          rw [hsc]
          have hexp : s - j + j = s := by omega
          calc D0_rf ^ (s - j) * rOf j * D0_rf ^ j
              = (D0_rf ^ (s - j) * D0_rf ^ j) * rOf j := by ring
            _ = D0_rf ^ s * rOf j := by rw [← pow_add, hexp]
        · by_cases hjeq : j = s
          · subst hjeq
            have hψs : ψ.coeff s = 1 := by
              rw [← hψ_deg, ← Polynomial.leadingCoeff, hψM.leadingCoeff]
            have hr_s : rOf s = 1 := by
              dsimp only [rOf]
              have h1 : π.coeff s = 1 := by
                rw [← Polynomial.leadingCoeff, hπM.leadingCoeff]
              rw [h1, map_one]
            rw [hψs, map_one, one_mul, hr_s, mul_one]
          · have hψ0 : ψ.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hr0 : rOf j = 0 := by
              dsimp only [rOf]
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
            rw [hψ0, map_zero, zero_mul, hr0, mul_zero]
      rw [← irreducible_comp_C_mul_X hD0_rf_ne, hcomp_eq]
      have huD : IsUnit (Polynomial.C (D0_rf ^ s)) :=
        (isUnit_iff_ne_zero.mpr (pow_ne_zero s hD0_rf_ne)).map Polynomial.C
      have hassoc : Associated π_rf (Polynomial.C (D0_rf ^ s) * π_rf) :=
        ⟨huD.unit, mul_comm _ _⟩
      exact hassoc.irreducible_iff.mp hπ_rf_irred
    have hroots_ex : ∀ k : ℕ, ∃ rs : List (AlgebraicClosure ℚ),
        ψ.map (Polynomial.evalRingHom (k : AlgebraicClosure ℚ)) =
          (rs.map fun α => Polynomial.X - Polynomial.C α).prod := fun k => by
      set pk := ψ.map (Polynomial.evalRingHom (k : AlgebraicClosure ℚ))
      have hpk_M : pk.Monic := hψM.map _
      have hsp := Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits pk) hpk_M
      obtain ⟨rs, hrs⟩ := Quot.exists_rep pk.roots
      refine ⟨rs, ?_⟩
      rw [hsp, ← hrs]
      rfl
    choose rootsFun hrootsFun using hroots_ex
    exact ⟨{
      isX := false, h_isX := fun h => absurd h (by decide),
      s := s, π := π, u := u, D0 := D0, ψ := ψ, roots := rootsFun,
      hs_pos := fun _ => hs_pos, hdeg_h := fun _ => hdeg_h,
      hπM := fun _ => hπM, hπ_deg := fun _ => rfl,
      hπ_irred := fun _ => hπ_irred, hπ_ne_X := fun _ => hπ_ne_X,
      hπ0_ne := fun _ => hπ0_ne, hu_eq := fun _ => hu.symm,
      hD0_ne := fun _ _ => hD0_ne, hψM := fun _ _ => hψM,
      hψ_deg := fun _ _ => hψ_deg, hψ_irred := fun _ _ => hψ_irred,
      hψ_scale := fun _ _ => hψ_scale, hψ_roots := fun _ _ => hrootsFun }⟩

private noncomputable def fsRf [DecidableEq (AlgebraicClosure ℚ)]
    (r : RatFunc (AlgebraicClosure ℚ)) : Finset (AlgebraicClosure ℚ) :=
  finsetOfPoly r.num ∪ finsetOfPoly r.denom

private noncomputable def fsSkew [DecidableEq (AlgebraicClosure ℚ)]
    {m : ℕ} {ω : AlgebraicClosure ℚ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (g : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm) : Finset (AlgebraicClosure ℚ) :=
  (Finset.range (degX g + 1)).biUnion fun j => fsRf (g.coeff j)

private noncomputable def fsCent [DecidableEq (AlgebraicClosure ℚ)] (m : ℕ) (hm : 0 < m)
    (π : QuantumPlaneCenter (AlgebraicClosure ℚ) m) : Finset (AlgebraicClosure ℚ) :=
  (Finset.range (π.natDegree + 1)).biUnion fun j =>
    fsRf ((centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm (π.coeff j))

private noncomputable def fsBivar [DecidableEq (AlgebraicClosure ℚ)]
    (ψ : (AlgebraicClosure ℚ)[X][X]) : Finset (AlgebraicClosure ℚ) :=
  (Finset.range (ψ.natDegree + 1)).biUnion fun j => finsetOfPoly (ψ.coeff j)

private noncomputable def bndOfPlan {m : ℕ} {ω : AlgebraicClosure ℚ}
    {hω : IsPrimitiveRoot ω m} {hm : 0 < m}
    {h : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm} (plan : QBarFactorPlan hω hm h) : ℕ :=
  ((Finset.range (plan.ψ.natDegree + 1)).sup fun j => (plan.ψ.coeff j).natDegree + 1) + 1

private noncomputable def fsPlan [DecidableEq (AlgebraicClosure ℚ)]
    {m : ℕ} {ω : AlgebraicClosure ℚ} {hω : IsPrimitiveRoot ω m} {hm : 0 < m}
    {h : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm}
    (plan : QBarFactorPlan hω hm h) : Finset (AlgebraicClosure ℚ) :=
  fsSkew hω hm h ∪ fsSkew hω hm plan.u ∪ fsCent m hm plan.π ∪ finsetOfPoly plan.D0 ∪
    fsBivar plan.ψ ∪
    ((Finset.range (bndOfPlan plan + 1)).biUnion fun k => (plan.roots k).toFinset)

private theorem pullSkew_of_subset [DecidableEq (AlgebraicClosure ℚ)]
    {m : ℕ} {ω : AlgebraicClosure ℚ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P : RawAlgElem} (hPirr : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] AlgebraicClosure ℚ)
    {S : Finset (AlgebraicClosure ℚ)} (hcover : ∀ x ∈ S, ∃ c, rawAlgVal ι c = x)
    (g : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm) (hg : fsSkew hω hm g ⊆ S) :
    ∃ c : RawAlgSkew, rawSkewValid P c = true ∧ rawSkewVal hω hm ι c = g := by
  have hcoeff : ∀ j : ℕ, ∃ c : RawAlgRatFunc, rawRfValid P c = true ∧
      rawRfVal ι c = g.coeff j := fun j => by
    by_cases hj : j < degX g + 1
    · have hr : fsRf (g.coeff j) ⊆ S := fun x hx =>
        hg (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hx⟩)
      obtain ⟨cn, hcn⟩ := exists_rawPoly_of_subset ι fun x hx =>
        hcover x (hr (Finset.mem_union_left _ hx))
      obtain ⟨cd, hcd⟩ := exists_rawPoly_of_subset ι fun x hx =>
        hcover x (hr (Finset.mem_union_right _ hx))
      refine ⟨(cn, cd), (rawRfValid_iff hPirr ι _).mpr (hcd.symm ▸ RatFunc.denom_ne_zero _), ?_⟩
      rw [rawRfVal_eq, hcn, hcd, RatFunc.num_div_denom]
    · exact ⟨rawRfZero, rawRfValid_zero hPirr ι, by
        rw [rawRfVal_zero, coeff_eq_zero_of_degX_lt (by omega)]⟩
  choose cf hcf_v hcf_val using hcoeff
  refine ⟨(List.range (degX g + 1)).map cf, (rawSkewValid_iff _ _).mpr fun x hx => ?_, ?_⟩
  · rw [List.mem_map] at hx; rcases hx with ⟨j, _, rfl⟩; exact hcf_v j
  · ext j
    rw [rawSkewVal_coeff]
    by_cases hj : j < degX g + 1
    · rw [list_getD_of_lt _ _ (by simp [hj]), List.getElem_map, List.getElem_range, hcf_val]
    · rw [list_getD_of_le _ _ (by simp; omega), rawRfVal_zero]
      symm; exact coeff_eq_zero_of_degX_lt (by omega)

private theorem pull_factor_cert [DecidableEq (AlgebraicClosure ℚ)]
    {m : ℕ} {ω : AlgebraicClosure ℚ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    {P ω_E : RawAlgElem} (hPirr : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] AlgebraicClosure ℚ)
    (hω_E_val : rawAlgVal ι ω_E = ω)
    {h : QuantumPlaneRing (AlgebraicClosure ℚ) hω hm} (hhM : IsMonic h)
    (plan : QBarFactorPlan hω hm h)
    {S : Finset (AlgebraicClosure ℚ)} (hcover : ∀ x ∈ S, ∃ c, rawAlgVal ι c = x)
    (hfs_sub : fsPlan plan ⊆ S) :
    ∃ hc : RawAlgSkew × RawFactorCert,
      rawSkewValid P hc.1 = true ∧ rawSkewVal hω hm ι hc.1 = h ∧
      rawFactorCertCheck P m ω_E hc = true := by
  have hsub_h : fsSkew hω hm h ⊆ S :=
    Finset.Subset.trans (fun x hx => by simp [fsPlan, hx]) hfs_sub
  obtain ⟨h_c, hh_v, hh_val⟩ := pullSkew_of_subset hω hm hPirr ι hcover h hsub_h
  cases hisX : plan.isX with
  | true =>
    refine ⟨(h_c, none), hh_v, hh_val, ?_⟩
    exact (rawSkewIsX_iff hω hm hPirr ι h_c).mpr ⟨hh_v, hh_val.trans (plan.h_isX hisX)⟩
  | false =>
    have hu_sub : fsSkew hω hm plan.u ⊆ S :=
      Finset.Subset.trans (fun x hx => by simp [fsPlan, hx]) hfs_sub
    have hπ_sub : fsCent m hm plan.π ⊆ S :=
      Finset.Subset.trans (fun x hx => by simp [fsPlan, hx]) hfs_sub
    have hD0_sub : finsetOfPoly plan.D0 ⊆ S :=
      Finset.Subset.trans (fun x hx => by simp [fsPlan, hx]) hfs_sub
    have hψ_sub : fsBivar plan.ψ ⊆ S :=
      Finset.Subset.trans (fun x hx => by simp [fsPlan, hx]) hfs_sub
    obtain ⟨u_c, hu_v, hu_val⟩ := pullSkew_of_subset hω hm hPirr ι hcover plan.u hu_sub
    have hπ_coeff : ∀ j : ℕ, ∃ c : RawAlgRatFunc, rawRfValid P c = true ∧
        rawPolyVal ι c.1 = ((centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm
          (plan.π.coeff j)).num ∧
        rawPolyVal ι c.2 = ((centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm
          (plan.π.coeff j)).denom := fun j => by
      set r := (centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm (plan.π.coeff j)
      by_cases hj : j < plan.π.natDegree + 1
      · have hr_sub : fsRf r ⊆ S := fun x hx =>
          hπ_sub (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hx⟩)
        obtain ⟨cn, hcn⟩ := exists_rawPoly_of_subset ι fun x hx =>
          hcover x (hr_sub (Finset.mem_union_left _ hx))
        obtain ⟨cd, hcd⟩ := exists_rawPoly_of_subset ι fun x hx =>
          hcover x (hr_sub (Finset.mem_union_right _ hx))
        exact ⟨(cn, cd), (rawRfValid_iff hPirr ι _).mpr (hcd.symm ▸ RatFunc.denom_ne_zero r),
          hcn, hcd⟩
      · have hr0 : r = 0 := by
          simp [r, Polynomial.coeff_eq_zero_of_natDegree_lt (p := plan.π) (n := j) (by omega)]
        exact ⟨rawRfZero, rawRfValid_zero hPirr ι,
          by rw [rawRfZero_eq, rawPolyVal_nil, hr0, RatFunc.num_zero],
          by rw [rawRfZero_eq, rawPolyVal_one, hr0, RatFunc.denom_zero]⟩
    choose πf hπf_v hπf_num hπf_den using hπ_coeff
    let π_c : RawAlgCentral := (List.range (plan.s + 1)).map πf
    have hπ_c_v : rawSkewValid P π_c = true := (rawSkewValid_iff P π_c).mpr fun x hx => by
      rw [List.mem_map] at hx; rcases hx with ⟨j, _, rfl⟩; exact hπf_v j
    have hπ_c_val : rawCentralVal hm ι π_c = plan.π := by
      ext j
      rw [rawCentralVal_coeff hm]
      by_cases hj : j < plan.s + 1
      · rw [list_getD_of_lt _ _ (by simp [π_c, hj]), List.getElem_map, List.getElem_range,
          rawRfVal_eq, hπf_num, hπf_den, RatFunc.num_div_denom, AlgEquiv.apply_symm_apply]
      · rw [list_getD_of_le _ _ (by simp [π_c]; omega), rawRfVal_zero, map_zero]
        have hdeg := plan.hπ_deg hisX
        exact congrArg Subtype.val
          (Polynomial.coeff_eq_zero_of_natDegree_lt (p := plan.π) (n := j) (by omega)).symm
    obtain ⟨D0_c, hD0_val⟩ := exists_rawPoly_of_subset ι fun x hx => hcover x (hD0_sub hx)
    have hψ_coeff_pull : ∀ j < plan.s + 1, ∃ c : RawAlgPoly,
        rawPolyVal ι c = plan.ψ.coeff j ∧ c.length ≤ (plan.ψ.coeff j).natDegree + 1 := by
      intro j _
      by_cases hj' : j < plan.ψ.natDegree + 1
      · have hsub : finsetOfPoly (plan.ψ.coeff j) ⊆ S := fun x hx =>
          hψ_sub (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj', hx⟩)
        have hex : ∀ r : ℕ, ∃ a : RawAlgElem, rawAlgVal ι a = (plan.ψ.coeff j).coeff r := fun r =>
          if hr : r < (plan.ψ.coeff j).natDegree + 1 then
            hcover _ (hsub (mem_finsetOfPoly_coeff _ r hr))
          else ⟨rawAlgZero, by
            rw [rawAlgVal_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩
        choose cf hcf using hex
        refine ⟨(List.range ((plan.ψ.coeff j).natDegree + 1)).map cf, ?_, by simp⟩
        ext r; rw [rawPolyVal_coeff]
        by_cases hr : r < (plan.ψ.coeff j).natDegree + 1
        · rw [list_getD_of_lt _ _ (by simp [hr]), List.getElem_map, List.getElem_range, hcf]
        · rw [list_getD_of_le _ _ (by simp; omega), rawAlgVal_zero]
          exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · exact ⟨[], by rw [rawPolyVal_nil]; exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          (by omega)).symm, by simp⟩
    let ψ_c : RawAlgBivar := (List.range (plan.s + 1)).map fun j =>
      if hj : j < plan.s + 1 then (hψ_coeff_pull j hj).choose else []
    have hψ_c_bnd : rawBivarDegBound ψ_c ≤ bndOfPlan plan := by
      refine rawBivarDegBound_le_of_forall_length_le fun c hc => ?_
      rw [List.mem_map] at hc; rcases hc with ⟨j, hj, rfl⟩
      have hlt := List.mem_range.mp hj
      simp only [hlt, ↓reduceDIte]
      have hlen := (hψ_coeff_pull j hlt).choose_spec.2
      by_cases hj' : j < plan.ψ.natDegree + 1
      · have hle_sup := Finset.le_sup (f := fun r => (plan.ψ.coeff r).natDegree + 1)
          (Finset.mem_range.mpr hj')
        dsimp only [bndOfPlan]; omega
      · have hdeg0 : (plan.ψ.coeff j).natDegree = 0 := by
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.natDegree_zero]
        dsimp only [bndOfPlan]; omega
    have hroots_pull : ∀ k : ℕ, k ≤ rawBivarDegBound ψ_c →
        ∃ rs : List RawAlgElem, rs.map (rawAlgVal ι) = plan.roots k := fun k hk => by
      have hk_mem : ∀ α ∈ plan.roots k, α ∈ S := fun α hα => hfs_sub (by
        have h1 : α ∈ (Finset.range (bndOfPlan plan + 1)).biUnion
            fun r => (plan.roots r).toFinset :=
          Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega), List.mem_toFinset.mpr hα⟩
        simp [fsPlan, h1])
      have hmap_ex : ∀ (l : List (AlgebraicClosure ℚ)), (∀ α ∈ l, α ∈ S) →
          ∃ rs : List RawAlgElem, rs.map (rawAlgVal ι) = l := fun l => by
        induction l with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons α t iht =>
          intro hl
          obtain ⟨a, ha⟩ := hcover α (hl α List.mem_cons_self)
          obtain ⟨ts, hts⟩ := iht fun β hβ => hl β (List.mem_cons_of_mem _ hβ)
          exact ⟨a :: ts, by simp [ha, hts]⟩
      exact hmap_ex (plan.roots k) hk_mem
    let roots_c : List (List RawAlgElem) := (List.range (rawBivarDegBound ψ_c + 1)).map fun k =>
      if hk : k ≤ rawBivarDegBound ψ_c then (hroots_pull k hk).choose else []
    refine ⟨(h_c, some (plan.s, π_c, u_c, D0_c, ψ_c, roots_c)), hh_v, hh_val, ?_⟩
    simp only [rawFactorCertCheck, rawIrredDataCheck, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨plan.hs_pos hisX, ?_⟩, hu_v⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (rawSkewIsMonicOfDeg_iff hω hm hPirr ι h_c plan.s).mpr
        ⟨hh_v, hh_val ▸ hhM, hh_val ▸ plan.hdeg_h hisX⟩
    · exact (rawCentralIsMonicOfDeg_iff hm hPirr ι π_c plan.s).mpr
        ⟨hπ_c_v, hπ_c_val ▸ plan.hπM hisX, hπ_c_val ▸ plan.hπ_deg hisX⟩
    · rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rawPolyIsZero_iff hPirr ι]
      have hpos := plan.hs_pos hisX
      have h0_eq : π_c.getD 0 rawRfZero = πf 0 := by
        rw [list_getD_of_lt _ _ (by simp [π_c])]; simp [π_c]
      rw [h0_eq, hπf_num 0]
      intro hz
      have hrf0 : (centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm (plan.π.coeff 0) = 0 := by
        rw [← RatFunc.num_div_denom
          ((centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm (plan.π.coeff 0)),
          hz, map_zero, zero_div]
      exact plan.hπ0_ne hisX
        ((centralBaseEquivRatFunc (AlgebraicClosure ℚ) hm).symm.injective (by simpa using hrf0))
    · rw [rawSkewEqb_iff hω hm hPirr ι]
      have hmul := rawSkewVal_mul hω hm hPirr ι hω_E_val hu_v hh_v
      have hce := rawSkewVal_centralEmbed hω hm hPirr ι hπ_c_v
      exact ⟨hmul.1, hce.1, by rw [hmul.2, hce.2, hu_val, hh_val, hπ_c_val, plan.hu_eq hisX]⟩
    · by_cases hs1 : plan.s = 1
      · simp [hs1]
      · have hs2 : 2 ≤ plan.s := by have := plan.hs_pos hisX; omega
        have hs_beq : (plan.s == 1) = false := beq_false_of_ne hs1
        simp only [hs_beq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        have hψ_c_val : rawBivarVal ι ψ_c = plan.ψ := by
          ext1; ext1 j; rw [rawBivarVal_coeff]
          by_cases hj : j < plan.s + 1
          · rw [list_getD_of_lt _ _ (by simp [ψ_c, hj])]
            simp only [ψ_c, List.getElem_map, List.getElem_range, hj, ↓reduceDIte]
            exact (hψ_coeff_pull j hj).choose_spec.1
          · rw [list_getD_of_le _ _ (by simp [ψ_c]; omega), rawPolyVal_nil]
            have hdeg := plan.hψ_deg hisX hs2
            exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, rawPolyIsZero_iff hPirr ι, hD0_val]
          exact plan.hD0_ne hisX hs2
        · refine rawAbsIrredCheck_complete hPirr ι hs2
            (hψ_c_val.symm ▸ plan.hψM hisX hs2)
            (hψ_c_val.symm ▸ plan.hψ_deg hisX hs2)
            (hψ_c_val.symm ▸ plan.hψ_irred hisX hs2) (by simp [roots_c]) fun k hk => ?_
          rw [hψ_c_val, plan.hψ_roots hisX hs2 k]
          set rs := (hroots_pull k hk).choose
          have hrs : rs.map (rawAlgVal ι) = plan.roots k := (hroots_pull k hk).choose_spec
          have hget : roots_c.getD k [] = rs := by
            rw [list_getD_of_lt _ _ (by simp [roots_c]; omega)]; simp [roots_c, hk, rs]
          rw [hget]
          have hmap : (rs.map fun α => Polynomial.X - Polynomial.C (rawAlgVal ι α)) =
              (plan.roots k).map fun α => Polynomial.X - Polynomial.C α := by
            rw [← hrs, List.map_map]; rfl
          rw [hmap]
        · rw [rawBivarScaleCheck, List.all_eq_true]
          intro j hj
          have hjs := List.mem_range.mp hj
          rw [rawPolyEqb_iff hPirr ι, rawPolyVal_mul hPirr.ne_zero,
            rawPolyVal_mul hPirr.ne_zero, rawPolyVal_pow hPirr.ne_zero, hD0_val]
          have hψj : rawPolyVal ι (ψ_c.getD j []) = plan.ψ.coeff j := by
            rw [← rawBivarVal_coeff, hψ_c_val]
          have hπj : π_c.getD j rawRfZero = πf j := by
            rw [list_getD_of_lt _ _ (by simp [π_c]; omega)]; simp [π_c]
          rw [hψj, hπj, hπf_num j, hπf_den j]
          exact plan.hψ_scale hisX hs2 j hjs

private theorem rawSkewValid_mapElem_of_valid {P₀ P emb_y : RawAlgElem}
    (hP₀irr : Irreducible (polyVal effectiveRat P₀))
    (hPirr : Irreducible (polyVal effectiveRat P))
    (ι₀ : AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] AlgebraicClosure ℚ)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] AlgebraicClosure ℚ)
    (hemb_y : rawAlgVal ι emb_y = ι₀ (AdjoinRoot.root (polyVal effectiveRat P₀)))
    {f₀ : RawAlgSkew} (hf₀_v : rawSkewValid P₀ f₀ = true) :
    rawSkewValid P (rawSkewMapElem P emb_y f₀) = true := by
  rw [rawSkewValid_iff]
  intro r hr
  rw [rawSkewMapElem_eq, List.mem_map] at hr; rcases hr with ⟨r₀, hr₀, rfl⟩
  rw [rawRfValid_iff hPirr ι]
  have hpoly_eq : rawPolyVal ι (rawPolyMapElem P emb_y r₀.2) = rawPolyVal ι₀ r₀.2 := by
    have halg : ∀ a : RawAlgElem,
        rawAlgVal ι (rawAlgEvalRatPoly P a emb_y) = rawAlgVal ι₀ a := fun a => by
      rw [rawAlgVal_evalRatPoly hPirr.ne_zero, hemb_y, rawAlgVal_eq, aeval_algHom_root]
    induction r₀.2 with
    | nil => rw [rawPolyMapElem_eq, List.map_nil, rawPolyVal_nil, rawPolyVal_nil]
    | cons c t ih =>
      rw [rawPolyMapElem_eq, List.map_cons, rawPolyVal_cons, rawPolyVal_cons,
        ← rawPolyMapElem_eq, ih, halg]
  rw [rawRfMapElem_eq, hpoly_eq]
  exact (rawRfValid_iff hP₀irr ι₀ r₀).mp ((rawSkewValid_iff P₀ f₀).mp hf₀_v r₀ hr₀)

private theorem exists_finset_covering_list
    {m : ℕ} {ω : AlgebraicClosure ℚ} (hω : IsPrimitiveRoot ω m) (hm : 0 < m)
    (hs : List (QuantumPlaneRing (AlgebraicClosure ℚ) hω hm))
    (hhs : ∀ h ∈ hs, IsMonic h ∧ Irreducible h) :
    ∃ S : Finset (AlgebraicClosure ℚ), ∀ (P ω_E : RawAlgElem),
      Irreducible (polyVal effectiveRat P) →
      ∀ (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] AlgebraicClosure ℚ),
      rawAlgVal ι ω_E = ω → (∀ x ∈ S, ∃ c, rawAlgVal ι c = x) →
      ∃ pairs : List (RawAlgSkew × RawFactorCert),
        (∀ h ∈ pairs.map Prod.fst, rawSkewValid P h = true) ∧
        (pairs.map Prod.fst).map (rawSkewVal hω hm ι) = hs ∧
        (∀ hc ∈ pairs, rawFactorCertCheck P m ω_E hc = true) := by
  classical
  induction hs with
  | nil => exact ⟨∅, fun _ _ _ _ _ _ => ⟨[], by simp, rfl, by simp⟩⟩
  | cons h t ih =>
    have hh := hhs h List.mem_cons_self
    obtain ⟨plan⟩ := exists_qbarFactorPlan hω hm hh.1 hh.2
    obtain ⟨St, hSt⟩ := ih fun x hx => hhs x (List.mem_cons_of_mem _ hx)
    refine ⟨fsPlan plan ∪ St, fun P ω_E hPirr ι hω_E hcover => ?_⟩
    obtain ⟨hc, hhc_v, hhc_val, hhc_chk⟩ :=
      pull_factor_cert hω hm hPirr ι hω_E hh.1 plan hcover Finset.subset_union_left
    obtain ⟨pt, hpt_v, hpt_map, hpt_chk⟩ :=
      hSt P ω_E hPirr ι hω_E fun x hx => hcover x (Finset.subset_union_right hx)
    refine ⟨hc :: pt, ?_, by simp [hhc_val, hpt_map], ?_⟩
    · intro x hx
      rw [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hxt
      · exact hhc_v
      · exact hpt_v x hxt
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hhc_chk
      · exact hpt_chk x hxt

private theorem exists_qbar_witness_parts {m : ℕ} (hm : 0 < m)
    {P₀ ω₀ : RawAlgElem} {f₀ : RawAlgSkew}
    (hP₀irr : Irreducible (polyVal effectiveRat P₀))
    (ι₀ : AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] AlgebraicClosure ℚ)
    (hω : IsPrimitiveRoot (rawAlgVal ι₀ ω₀) m)
    (hf₀_v : rawSkewValid P₀ f₀ = true) (hf₀M : IsMonic (rawSkewVal hω hm ι₀ f₀)) :
    ∃ (P emb_y : RawAlgElem) (pairs : List (RawAlgSkew × RawFactorCert)),
      (polyVal effectiveRat P).Monic ∧ Irreducible (polyVal effectiveRat P) ∧
      rawAlgEqb P (rawAlgEvalRatPoly P P₀ emb_y) rawAlgZero = true ∧
      rawSkewEqb P (rawSkewProd P (rawAlgEvalRatPoly P ω₀ emb_y) (pairs.map Prod.fst))
        (rawSkewMapElem P emb_y f₀) = true ∧
      ∀ hc ∈ pairs, rawFactorCertCheck P m (rawAlgEvalRatPoly P ω₀ emb_y) hc = true := by
  classical
  obtain ⟨hs, hhs_prod, hhs_all⟩ := exists_monic_irreducible_factorization _ hf₀M
  obtain ⟨S_hs, hS_hs⟩ := exists_finset_covering_list hω hm hs hhs_all
  obtain ⟨P, hPM, hPirr, ι, hcover⟩ :=
    exists_primitive_extension_covering ({ι₀ (AdjoinRoot.root (polyVal effectiveRat P₀))} ∪ S_hs)
  obtain ⟨emb_y, hemb_y⟩ := hcover (ι₀ (AdjoinRoot.root (polyVal effectiveRat P₀))) (by simp)
  have hP₀_root : rawAlgEqb P (rawAlgEvalRatPoly P P₀ emb_y) rawAlgZero = true := by
    rw [rawAlgEqb_iff hPirr ι, rawAlgVal_evalRatPoly hPirr.ne_zero, hemb_y, rawAlgVal_zero,
      aeval_algHom_root, AdjoinRoot.mk_self, map_zero]
  have hω_E_val : rawAlgVal ι (rawAlgEvalRatPoly P ω₀ emb_y) = rawAlgVal ι₀ ω₀ := by
    rw [rawAlgVal_evalRatPoly hPirr.ne_zero, hemb_y, aeval_algHom_root]
    exact (rawAlgVal_eq ι₀ ω₀).symm
  obtain ⟨pairs, hhs_v, hmap_hs, hpairs_chk⟩ := hS_hs P (rawAlgEvalRatPoly P ω₀ emb_y) hPirr ι
    hω_E_val fun x hx => hcover x (Finset.subset_union_right hx)
  refine ⟨P, emb_y, pairs, hPM, hPirr, hP₀_root, ?_, hpairs_chk⟩
  rw [rawSkewEqb_iff hω hm hPirr ι]
  have hprod_spec := rawSkewVal_prod hω hm hPirr ι hω_E_val hhs_v
  refine ⟨hprod_spec.1, rawSkewValid_mapElem_of_valid hP₀irr hPirr ι₀ ι hemb_y hf₀_v, ?_⟩
  rw [hprod_spec.2, rawSkewVal_mapElem hω hm hPirr.ne_zero ι₀ ι hemb_y f₀]
  exact (congrArg List.prod hmap_hs).trans hhs_prod.symm

/-- **Completeness**: every valid input `(P₀, ω₀, f₀)` admits a certified witness
`(P, emb_y, pairs)` satisfying `qbarFactorCheck m inp w = true`. -/
theorem exists_qbarFactorWitness {m : ℕ} (hm : 0 < m) (inp : QBarInput)
    (hvalid : isValidQBarInput m inp = true) :
    ∃ w : QBarWitness, qbarFactorCheck m inp w = true := by
  rcases inp with ⟨P₀, ω₀, f₀⟩
  unfold isValidQBarInput at hvalid
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨⟨⟨_, hP₀irr_b⟩, hωm_b⟩, hωlt_b⟩, hf₀_v⟩, ⟨d₀, _, hf₀_monic_b⟩⟩
  have hP₀irr : Irreducible (polyVal effectiveRat P₀) := (isIrredRatPoly_iff P₀).mp hP₀irr_b
  obtain ⟨ι₀⟩ := exists_qbar_embedding_of_irred hP₀irr
  have hω : IsPrimitiveRoot (rawAlgVal ι₀ ω₀) m := by
    rw [isPrimitiveRoot_iff_pow_check hm]
    refine ⟨?_, fun j hj0 hjm h1 => ?_⟩
    · have h := (rawAlgEqb_iff hP₀irr ι₀ _ _).mp hωm_b
      rwa [rawAlgVal_pow hP₀irr.ne_zero, rawAlgVal_one] at h
    · have hj := hωlt_b j (List.mem_range.mpr hjm)
      have hjne : (j == 0) = false := beq_false_of_ne (by omega)
      simp only [hjne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hj
      have htrue : rawAlgEqb P₀ (rawAlgPow P₀ ω₀ j) rawAlgOne = true := by
        rw [rawAlgEqb_iff hP₀irr ι₀, rawAlgVal_pow hP₀irr.ne_zero, rawAlgVal_one]; exact h1
      exact Bool.false_ne_true (hj.symm.trans htrue)
  obtain ⟨_, hf₀M, _⟩ := (rawSkewIsMonicOfDeg_iff hω hm hP₀irr ι₀ f₀ d₀).mp hf₀_monic_b
  obtain ⟨P, emb_y, pairs, hPM, hPirr, hP₀_root, hprod_b, hpairs_chk⟩ :=
    exists_qbar_witness_parts hm hP₀irr ι₀ hω hf₀_v hf₀M
  refine ⟨(P, emb_y, pairs), ?_⟩
  unfold qbarFactorCheck
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨⟨⟨(polyIsMonic_iff effectiveRat P).mpr hPM, (isIrredRatPoly_iff P).mpr hPirr⟩,
    hP₀_root⟩, hprod_b⟩, hpairs_chk⟩

private theorem qbarSearchPred_dom {m : ℕ} (hm : 0 < m) (inp : QBarInput) :
    ∃ w : QBarWitness, qbarSearchPred m inp w = true := by
  unfold qbarSearchPred
  cases hv : isValidQBarInput m inp
  · exact ⟨([], [], []), by simp⟩
  · exact exists_qbarFactorWitness hm inp hv

/-! ### Computability of `qbarSearchPred` and `algFactorQBar` -/

private theorem comp_rawBivarScaleCheck_gen {α E P : Type}
    [Primcodable α] [Primcodable E] [Primcodable P]
    (zP : P) (zR : P × P)
    (fP : α → E) (fs : α → ℕ) (fπ : α → List (P × P)) (fD0 : α → P) (fψ : α → List P)
    (hfP : Computable fP) (hfs : Computable fs) (hfπ : Computable fπ)
    (hfD0 : Computable fD0) (hfψ : Computable fψ)
    (pEqb : E → P → P → Bool) (hpEqb : Computable fun t : E × P × P => pEqb t.1 t.2.1 t.2.2)
    (pMul : E → P → P → P) (hpMul : Computable fun t : E × P × P => pMul t.1 t.2.1 t.2.2)
    (pPow : E → P → ℕ → P) (hpPow : Computable fun t : (E × P) × ℕ => pPow t.1.1 t.1.2 t.2) :
    Computable fun a : α =>
      (List.range (fs a)).all fun j =>
        pEqb (fP a)
          (pMul (fP a) ((fψ a).getD j zP) ((fπ a).getD j zR).2)
          (pMul (fP a) (pPow (fP a) (fD0 a) (fs a - j)) ((fπ a).getD j zR).1) := by
  have haP := hfP.comp (Computable.fst (α := α) (β := ℕ))
  have has := hfs.comp (Computable.fst (α := α) (β := ℕ))
  have haπ := hfπ.comp (Computable.fst (α := α) (β := ℕ))
  have haD0 := hfD0.comp (Computable.fst (α := α) (β := ℕ))
  have haψ := hfψ.comp (Computable.fst (α := α) (β := ℕ))
  have hj := Computable.snd (α := α) (β := ℕ)
  have hπj := (Primrec.list_getD zR).to_comp.comp haπ hj
  have hψj := (Primrec.list_getD zP).to_comp.comp haψ hj
  have hlhs := hpMul.comp (Computable.pair haP (Computable.pair hψj (Computable.snd.comp hπj)))
  have hpow := hpPow.comp (Computable.pair (Computable.pair haP haD0)
    (Primrec.nat_sub.to_comp.comp has hj))
  have hrhs := hpMul.comp (Computable.pair haP (Computable.pair hpow (Computable.fst.comp hπj)))
  exact computable_list_all (Primrec.list_range.to_comp.comp hfs)
    (hpEqb.comp (Computable.pair haP (Computable.pair hlhs hrhs))).to₂

private theorem comp_rawIrredDataCheck_gen {α E P R B : Type}
    [Primcodable α] [Primcodable E] [Primcodable P] [Primcodable R] [Primcodable B]
    (zR : P × P)
    (fP fω : α → E) (fh : α → List (P × P))
    (fs : α → ℕ) (fπ fu : α → List (P × P)) (fD0 : α → P) (fψ : α → B) (froots : α → R)
    (hfP : Computable fP) (hfω : Computable fω) (hfh : Computable fh)
    (hfs : Computable fs) (hfπ : Computable fπ) (hfu : Computable fu)
    (hfD0 : Computable fD0) (hfψ : Computable fψ) (hfroots : Computable froots)
    (sMonic : E → List (P × P) → ℕ → Bool)
    (hsMonic : Computable fun t : E × List (P × P) × ℕ => sMonic t.1 t.2.1 t.2.2)
    (sVal : E → List (P × P) → Bool) (hsVal : Computable₂ sVal)
    (pIsZ : E → P → Bool) (hpIsZ : Computable₂ pIsZ)
    (sEqb : E → List (P × P) → List (P × P) → Bool)
    (hsEqb : Computable fun t : E × List (P × P) × List (P × P) => sEqb t.1 t.2.1 t.2.2)
    (sMul : E → E → List (P × P) → List (P × P) → List (P × P))
    (hsMul : Computable fun t : E × E × List (P × P) × List (P × P) =>
      sMul t.1 t.2.1 t.2.2.1 t.2.2.2)
    (cEmb : List (P × P) → List (P × P)) (hcEmb : Computable cEmb)
    (absChk : E → B → ℕ → R → Bool)
    (habsChk : Computable fun t : E × B × ℕ × R => absChk t.1 t.2.1 t.2.2.1 t.2.2.2)
    (scChk : E → ℕ → List (P × P) → P → B → Bool)
    (hscChk : Computable fun t : (E × ℕ × List (P × P)) × P × B =>
      scChk t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) :
    Computable fun a : α =>
      decide (1 ≤ fs a) &&
      sMonic (fP a) (fh a) (fs a) &&
      sVal (fP a) (fu a) &&
      sMonic (fP a) (fπ a) (fs a) &&
      !(pIsZ (fP a) ((fπ a).getD 0 zR).1) &&
      sEqb (fP a) (sMul (fP a) (fω a) (fu a) (fh a)) (cEmb (fπ a)) &&
      (if fs a == 1 then true
       else !(pIsZ (fP a) (fD0 a)) && absChk (fP a) (fψ a) (fs a) (froots a) &&
         scChk (fP a) (fs a) (fπ a) (fD0 a) (fψ a)) := by
  have hc1 := Primrec.nat_le.decide.to_comp.comp (Computable.const 1) hfs
  have hc2 := hsMonic.comp (Computable.pair hfP (Computable.pair hfh hfs))
  have hc3 := hsVal.comp hfP hfu
  have hc4 := hsMonic.comp (Computable.pair hfP (Computable.pair hfπ hfs))
  have hc5 := Primrec.not.to_comp.comp (hpIsZ.comp hfP
    (Computable.fst.comp ((Primrec.list_getD zR).to_comp.comp hfπ (Computable.const 0))))
  have hc6 := hsEqb.comp (Computable.pair hfP
    (Computable.pair (hsMul.comp (Computable.pair hfP (Computable.pair hfω
      (Computable.pair hfu hfh)))) (hcEmb.comp hfπ)))
  have helse := Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      (Primrec.not.to_comp.comp (hpIsZ.comp hfP hfD0))
      (habsChk.comp (Computable.pair hfP (Computable.pair hfψ (Computable.pair hfs hfroots)))))
    (hscChk.comp (Computable.pair (Computable.pair hfP (Computable.pair hfs hfπ))
      (Computable.pair hfD0 hfψ)))
  have hc7 : Computable fun a : α =>
      if fs a == 1 then true
      else !(pIsZ (fP a) (fD0 a)) && absChk (fP a) (fψ a) (fs a) (froots a) &&
        scChk (fP a) (fs a) (fπ a) (fD0 a) (fψ a) :=
    (Computable.cond (Primrec.beq.to_comp.comp hfs (Computable.const 1))
      (Computable.const true) helse).of_eq fun a => by simp [Bool.cond_eq_ite]
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp
          (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hc1 hc2) hc3) hc4) hc5) hc6) hc7

private theorem comp_rawFactorCertCheck_aux {E S D : Type}
    [Primcodable E] [Primcodable S] [Primcodable D]
    (isX : E → S → Bool) (hisX : Computable₂ isX)
    (dChk : E → E → S → D → Bool)
    (hdChk : Computable fun t : (E × E) × S × D => dChk t.1.1 t.1.2 t.2.1 t.2.2) :
    Computable fun t : (E × E) × S × Option D =>
      match t.2.2 with
      | none => isX t.1.1 t.2.1
      | some data => dChk t.1.1 t.1.2 t.2.1 data := by
  have hcases := Computable.option_casesOn
    (Computable.snd.comp (Computable.snd (α := E × E) (β := S × Option D)))
    (hisX.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (hdChk.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
        Computable.snd))).to₂
  exact hcases.of_eq fun t => by cases t.2.2 <;> rfl

section PrivateQBarComp

/-- Local `Primcodable` instance on rational codes for `QBar` computability proofs. -/
local instance instPrimRatCodeQBar : Primcodable effectiveRat.Code := effectiveRat.prim

private theorem comp_qbarFactorCheck (m : ℕ) :
    Computable₂ (qbarFactorCheck m) := by
  have hsc : Computable fun t : (RawAlgElem × ℕ × RawAlgCentral) × RawAlgPoly × RawAlgBivar =>
      rawBivarScaleCheck t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 :=
    @comp_rawBivarScaleCheck_gen
      ((RawAlgElem × ℕ × RawAlgCentral) × RawAlgPoly × RawAlgBivar)
      RawAlgElem RawAlgPoly _ _ _ [] rawRfZero
      (fun t => t.1.1) (fun t => t.1.2.1) (fun t => t.1.2.2) (fun t => t.2.1) (fun t => t.2.2)
      (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)
      rawPolyEqb comp_rawPolyEqb rawPolyMul comp_rawPolyMul rawPolyPow comp_rawPolyPow
  have hirrD : Computable fun t : (RawAlgElem × RawAlgElem) × RawAlgSkew × RawIrredData =>
      rawIrredDataCheck t.1.1 m t.1.2 t.2.1 t.2.2 :=
    @comp_rawIrredDataCheck_gen
      ((RawAlgElem × RawAlgElem) × RawAlgSkew × RawIrredData)
      RawAlgElem RawAlgPoly (List (List RawAlgElem)) RawAlgBivar _ _ _ _ _ rawRfZero
      (fun t => t.1.1) (fun t => t.1.2) (fun t => t.2.1)
      (fun t => t.2.2.1) (fun t => t.2.2.2.1) (fun t => t.2.2.2.2.1)
      (fun t => t.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.1) (fun t => t.2.2.2.2.2.2.2)
      (Computable.fst.comp Computable.fst)
      (Computable.snd.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.snd.comp Computable.snd))))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))))))
      rawSkewIsMonicOfDeg comp_rawSkewIsMonicOfDeg rawSkewValid comp_rawSkewValid
      rawPolyIsZero comp_rawPolyIsZero rawSkewEqb comp_rawSkewEqb rawSkewMul comp_rawSkewMul
      (rawCentralEmbed m) (comp_rawCentralEmbed m) rawAbsIrredCheck comp_rawAbsIrredCheck
      rawBivarScaleCheck hsc
  have hcert : Computable fun t : (RawAlgElem × RawAlgElem) × RawAlgSkew × RawFactorCert =>
      rawFactorCertCheck t.1.1 m t.1.2 t.2 :=
    (@comp_rawFactorCertCheck_aux RawAlgElem RawAlgSkew RawIrredData _ _ _
      rawSkewIsX comp_rawSkewIsX (fun P ω h d => rawIrredDataCheck P m ω h d) hirrD).of_eq
      fun t => by rcases t with ⟨⟨P, ω⟩, h, c⟩; cases c <;> rfl
  have hP₀ : Computable fun t : QBarInput × QBarWitness => t.1.1 :=
    Computable.fst.comp Computable.fst
  have hω₀ : Computable fun t : QBarInput × QBarWitness => t.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hf₀ : Computable fun t : QBarInput × QBarWitness => t.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hP : Computable fun t : QBarInput × QBarWitness => t.2.1 :=
    Computable.fst.comp Computable.snd
  have hemb : Computable fun t : QBarInput × QBarWitness => t.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hpairs : Computable fun t : QBarInput × QBarWitness => t.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hωE := comp_rawAlgEvalRatPoly.comp (Computable.pair hP (Computable.pair hω₀ hemb))
  have hhs := computable_list_map hpairs (Computable.fst.comp Computable.snd).to₂
  have hc3 := comp_rawAlgEqb.comp (Computable.pair hP (Computable.pair
    (comp_rawAlgEvalRatPoly.comp (Computable.pair hP (Computable.pair hP₀ hemb)))
    (Computable.const rawAlgZero)))
  have hc4 := comp_rawSkewEqb.comp (Computable.pair hP
    (Computable.pair (comp_rawSkewProd.comp (Computable.pair hP (Computable.pair hωE hhs)))
      (comp_rawSkewMapElem.comp (Computable.pair hP (Computable.pair hemb hf₀)))))
  have hc5 := computable_list_all hpairs
    (hcert.comp (Computable.pair
      (Computable.pair (hP.comp Computable.fst) (hωE.comp Computable.fst))
      Computable.snd)).to₂
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp ((comp_polyIsMonic effectiveRat).comp hP)
      (comp_isIrredRatPoly.comp hP)) hc3) hc4) hc5

private theorem comp_isValidQBarInput (m : ℕ) :
    Computable (isValidQBarInput m) := by
  have hP₀ : Computable fun inp : QBarInput => inp.1 := Computable.fst
  have hω₀ : Computable fun inp : QBarInput => inp.2.1 := Computable.fst.comp Computable.snd
  have hf₀ : Computable fun inp : QBarInput => inp.2.2 := Computable.snd.comp Computable.snd
  have hc3 := comp_rawAlgEqb.comp (Computable.pair hP₀
    (Computable.pair (comp_rawAlgPow.comp (Computable.pair (Computable.pair hP₀ hω₀)
      (Computable.const m))) (Computable.const rawAlgOne)))
  have hpred : Computable₂ fun (inp : QBarInput) (k : ℕ) =>
      cond (k == 0) true (!(rawAlgEqb inp.1 (rawAlgPow inp.1 inp.2.1 k) rawAlgOne)) :=
    Computable.cond (Primrec.beq.to_comp.comp Computable.snd (Computable.const 0))
      (Computable.const true)
      (Primrec.not.to_comp.comp (comp_rawAlgEqb.comp (Computable.pair (hP₀.comp Computable.fst)
        (Computable.pair (comp_rawAlgPow.comp (Computable.pair
          (Computable.pair (hP₀.comp Computable.fst) (hω₀.comp Computable.fst)) Computable.snd))
          (Computable.const rawAlgOne)))))
  have hc4 : Computable fun inp : QBarInput =>
      (List.range m).all fun k =>
        if k == 0 then true else !(rawAlgEqb inp.1 (rawAlgPow inp.1 inp.2.1 k) rawAlgOne) :=
    (computable_list_all (Computable.const (List.range m)) hpred).of_eq fun inp => by
      congr 1; funext k; simp [Bool.cond_eq_ite]
  have hc6 := computable_list_any (Primrec.list_range.to_comp.comp
    (Primrec.succ.to_comp.comp (Primrec.list_length.to_comp.comp hf₀)))
    (comp_rawSkewIsMonicOfDeg.comp (Computable.pair (hP₀.comp Computable.fst)
      (Computable.pair (hf₀.comp Computable.fst) Computable.snd))).to₂
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp ((comp_polyIsMonic effectiveRat).comp hP₀)
      (comp_isIrredRatPoly.comp hP₀)) hc3) hc4) (comp_rawSkewValid.comp hP₀ hf₀)) hc6

private theorem comp_qbarSearchPred (m : ℕ) :
    Computable₂ (qbarSearchPred m) :=
  (Computable.cond ((comp_isValidQBarInput m).comp Computable.fst)
    (comp_qbarFactorCheck m) (Computable.const true)).of_eq fun p => by
      simp [qbarSearchPred, Bool.cond_eq_ite]

end PrivateQBarComp

/-! ### Total Computable Factorization Algorithm and Theorem 12.2 -/

/-- Total computable complete-factorization algorithm in the exact algebraic model over `ℚ̄`
(**Theorem 12.2**). Given `inp = (P₀, ω₀, f₀)` representing a monic skew polynomial over
`E₀ = ℚ[Y]/(P₀)`, returns `(P, emb_y, hs)` representing a finite extension `E = ℚ[Y]/(P)`
containing `E₀` and a complete monic irreducible factorization of `f₀` in `ℚ̄(t)[x; σ]`. -/
noncomputable def algFactorQBar {m : ℕ} (hm : 0 < m) (inp : QBarInput) : QBarOutput :=
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  let w := searchWitness (qbarSearchPred m) (qbarSearchPred_dom hm) inp
  (w.1, w.2.1, w.2.2.map Prod.fst)

/-- Canonical `Primcodable` instance on `QBarInput` derived from `effectiveRat.prim`. -/
noncomputable abbrev primQBarInput : Primcodable QBarInput :=
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim; inferInstance

/-- Canonical `Primcodable` instance on `QBarOutput` derived from `effectiveRat.prim`. -/
noncomputable abbrev primQBarOutput : Primcodable QBarOutput :=
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim; inferInstance

theorem comp_algFactorQBar {m : ℕ} (hm : 0 < m) :
    @Computable QBarInput QBarOutput primQBarInput primQBarOutput (algFactorQBar hm) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  have hw := computable_searchWitness (comp_qbarSearchPred m) (hdom := qbarSearchPred_dom hm)
  exact Computable.pair (Computable.fst.comp hw)
    (Computable.pair (Computable.fst.comp (Computable.snd.comp hw))
      (computable_list_map (Computable.snd.comp (Computable.snd.comp hw))
        (Computable.fst.comp Computable.snd).to₂))

/-- **Theorem 12.2** (`thm:qbardec`, `main.tex:1415–1421`): in the exact algebraic model over `ℚ̄`,
complete factorization in `ℚ̄(t)[x; σ]` is decidable. The total computable algorithm
`algFactorQBar hm` takes any valid monic input `(P₀, ω₀, f₀)` over an explicit finite extension
`E₀ = ℚ[Y]/(P₀) ⊂ ℚ̄` (equipped with any `ℚ`-embedding `ι₀ : E₀ →ₐ[ℚ] ℚ̄` sending `ω₀` to a
primitive `m`-th root of unity `ω`) and returns `(P, emb_y, hs)` defining a finite extension
`E = ℚ[Y]/(P)` with an embedding `φ : E₀ →ₐ[ℚ] E` that extends to `ι : E →ₐ[ℚ] ℚ̄` (`ι ∘ φ = ι₀`),
such that for every compatible embedding `ι`, `hs` maps to a complete monic irreducible
factorization of `f₀` in `ℚ̄(t)[x; σ]`. -/
theorem thm_qbardec {m : ℕ} (hm : 0 < m) :
    @Computable QBarInput QBarOutput primQBarInput primQBarOutput (algFactorQBar hm) ∧
    ∀ (P₀ ω₀ : RawAlgElem) (f₀ : RawAlgSkew),
      (polyVal effectiveRat P₀).Monic →
      Irreducible (polyVal effectiveRat P₀) →
      ∀ (ι₀ : AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] AlgebraicClosure ℚ)
        (hω : IsPrimitiveRoot (rawAlgVal ι₀ ω₀) m),
        rawSkewValid P₀ f₀ = true →
        IsMonic (rawSkewVal hω hm ι₀ f₀) →
        let out := algFactorQBar hm (P₀, ω₀, f₀)
        (polyVal effectiveRat out.1).Monic ∧
        Irreducible (polyVal effectiveRat out.1) ∧
        ∃ (φ : AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] AdjoinRoot (polyVal effectiveRat out.1)),
          φ (AdjoinRoot.root (polyVal effectiveRat P₀)) =
            AdjoinRoot.mk (polyVal effectiveRat out.1) (polyVal effectiveRat out.2.1) ∧
          (∃ ι : AdjoinRoot (polyVal effectiveRat out.1) →ₐ[ℚ] AlgebraicClosure ℚ,
            ι.comp φ = ι₀) ∧
          (∀ ι : AdjoinRoot (polyVal effectiveRat out.1) →ₐ[ℚ] AlgebraicClosure ℚ,
            ι.comp φ = ι₀ →
            (∀ h ∈ out.2.2, rawSkewValid out.1 h = true ∧
              IsMonic (rawSkewVal hω hm ι h) ∧ Irreducible (rawSkewVal hω hm ι h)) ∧
            (out.2.2.map (rawSkewVal hω hm ι)).prod = rawSkewVal hω hm ι₀ f₀) := by
  refine ⟨comp_algFactorQBar hm, fun P₀ ω₀ f₀ hP₀M hP₀irr ι₀ hω hf₀_v hf₀M => ?_⟩
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  -- First show `isValidQBarInput m (P₀, ω₀, f₀) = true`
  have hdeg_le : degX (rawSkewVal hω hm ι₀ f₀) ≤ f₀.length := by
    rw [degX_le_iff]
    intro n hn
    rw [rawSkewVal_coeff, list_getD_of_le _ _ (by omega), rawRfVal_zero]
  have hvalid : isValidQBarInput m (P₀, ω₀, f₀) = true := by
    unfold isValidQBarInput
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨⟨(polyIsMonic_iff effectiveRat P₀).mpr hP₀M,
        (isIrredRatPoly_iff P₀).mpr hP₀irr⟩, ?_⟩, ?_⟩, hf₀_v⟩, ?_⟩
    · rw [rawAlgEqb_iff hP₀irr ι₀, rawAlgVal_pow hP₀irr.ne_zero, rawAlgVal_one]
      exact hω.pow_eq_one
    · intro k hk
      have hkm := List.mem_range.mp hk
      by_cases hk0 : k = 0
      · simp [hk0]
      · have hne : (k == 0) = false := beq_false_of_ne hk0
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff,
          ne_eq, rawAlgEqb_iff hP₀irr ι₀, rawAlgVal_pow hP₀irr.ne_zero, rawAlgVal_one]
        exact ((isPrimitiveRoot_iff_pow_check hm).mp hω).2 k (Nat.pos_of_ne_zero hk0) hkm
    · refine ⟨degX (rawSkewVal hω hm ι₀ f₀), List.mem_range.mpr (by omega), ?_⟩
      exact (rawSkewIsMonicOfDeg_iff hω hm hP₀irr ι₀ f₀ _).mpr ⟨hf₀_v, hf₀M, rfl⟩
  set w := searchWitness (qbarSearchPred m) (qbarSearchPred_dom hm) (P₀, ω₀, f₀)
  have hsp : qbarSearchPred m (P₀, ω₀, f₀) w = true :=
    searchWitness_spec (qbarSearchPred m) (qbarSearchPred_dom hm) (P₀, ω₀, f₀)
  simp only [qbarSearchPred, hvalid, ↓reduceIte] at hsp
  unfold qbarFactorCheck at hsp
  simp only [Bool.and_eq_true, List.all_eq_true] at hsp
  rcases hsp with ⟨⟨⟨⟨hPM_b, hPirr_b⟩, hroot_b⟩, hprod_b⟩, hcerts_b⟩
  have hPM : (polyVal effectiveRat w.1).Monic := (polyIsMonic_iff effectiveRat w.1).mp hPM_b
  have hPirr : Irreducible (polyVal effectiveRat w.1) := (isIrredRatPoly_iff w.1).mp hPirr_b
  let φ : AdjoinRoot (polyVal effectiveRat P₀) →ₐ[ℚ] AdjoinRoot (polyVal effectiveRat w.1) :=
    mkAdjoinRootHom hPirr hroot_b
  refine ⟨hPM, hPirr, φ, mkAdjoinRootHom_root hPirr hroot_b,
    exists_lift_embedding_qbar hP₀irr hPirr φ ι₀, fun ι hι => ?_⟩
  let ι' : AdjoinRoot (polyVal effectiveRat w.1) →ₐ[ℚ] AlgebraicClosure ℚ := ι
  have hemb : rawAlgVal ι' w.2.1 = ι₀ (AdjoinRoot.root (polyVal effectiveRat P₀)) := by
    have h1 := congrArg (fun g => g (AdjoinRoot.root (polyVal effectiveRat P₀))) hι
    change ι' (φ (AdjoinRoot.root (polyVal effectiveRat P₀))) =
      ι₀ (AdjoinRoot.root (polyVal effectiveRat P₀)) at h1
    rw [mkAdjoinRootHom_root] at h1
    exact (rawAlgVal_eq ι' w.2.1).trans h1
  have hωE : rawAlgVal ι' (rawAlgEvalRatPoly w.1 ω₀ w.2.1) = rawAlgVal ι₀ ω₀ := by
    rw [rawAlgVal_evalRatPoly hPirr.ne_zero, hemb, rawAlgVal_eq, ← AdjoinRoot.aeval_eq,
      Polynomial.aeval_algHom_apply]
  have hall_h : ∀ h ∈ w.2.2.map Prod.fst, rawSkewValid w.1 h = true ∧
      IsMonic (rawSkewVal hω hm ι' h) ∧ Irreducible (rawSkewVal hω hm ι' h) := by
    intro h hh
    rw [List.mem_map] at hh
    rcases hh with ⟨hc, hhc, rfl⟩
    exact rawFactorCertCheck_sound hω hm hPirr ι' hωE (hcerts_b hc hhc)
  refine ⟨hall_h, ?_⟩
  have hprod_eq := ((rawSkewEqb_iff hω hm hPirr ι' _ _).mp hprod_b).2.2
  rw [(rawSkewVal_prod hω hm hPirr ι' hωE fun h hh => (hall_h h hh).1).2,
    rawSkewVal_mapElem hω hm hPirr.ne_zero ι₀ ι' hemb f₀] at hprod_eq
  exact hprod_eq

end QBarDecidabilitySection

end

end Papers.arxiv_2607_02751
