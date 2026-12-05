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

public import Papers.arxiv_2607_02751.RawAlgArith

/-!
# Zero-Inversion Absolute Irreducibility Certificates over `ℚ̄(T)[χ]`

Building on `RawAlgArith`, this module defines bivariate arithmetic over `(ℚ[Y]/(P))[T][χ]`,
rational-basis Lagrange interpolation `rawBivarInterp`, top-down monic synthetic division
`rawBivarModByMonic`, and the computable certificate checker `rawAbsIrredCheck` certifying
absolute irreducibility in `ℚ̄(T)[χ]` without any field inversions in `ℚ[Y]/(P)`.

## Main definitions

- `RawAlgBivar`, `rawBivarVal`, `rawBivarSub`, `rawBivarIsZero`, `rawBivarEvalNat`,
  `rawBivarDegBound`, `rawBivarInterp`, `rawBivarModByMonic`, `rawBivarIsMonicOfDeg`.
- `rawAbsIrredCheck`: computable verifier for absolute irreducibility of a monic `ψ ∈ E[T][χ]`
  of `χ`-degree `s ≥ 2` given its linear splittings over `E` at `T = 0, …, B`.

## Main results

- `rawAbsIrredCheck_sound`: soundness over every `ℚ`-field `k` and every embedding
  `ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k`.
- `rawAbsIrredCheck_complete`: completeness whenever `ψ` is irreducible in `k(T)[χ]` and `roots`
  records the linear splittings at `T = 0, …, B`.
- `comp_rawAbsIrredCheck`: uniform Turing computability in `(P, ψ, s, roots)`.
-/

namespace Papers.arxiv_2607_02751

public section

section EffectiveQBarCertificate

open Polynomial

/-- Bivariate polynomial in `(ℚ[Y]/(P))[T][χ]`. -/
abbrev RawAlgBivar := List RawAlgPoly

/-- Evaluation of `ψ : RawAlgBivar` into `k[X][X]` via `ι : AdjoinRoot (polyVal P) →ₐ[ℚ] k`. -/
noncomputable def rawBivarVal {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (ψ : RawAlgBivar) : k[X][X] :=
  ψ.foldr (fun c acc => Polynomial.C (rawPolyVal ι c) + acc * Polynomial.X) 0

theorem rawBivarVal_nil {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) :
    rawBivarVal ι [] = 0 := by rfl

theorem rawBivarVal_cons {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (c : RawAlgPoly) (t : RawAlgBivar) :
    rawBivarVal ι (c :: t) = Polynomial.C (rawPolyVal ι c) + rawBivarVal ι t * Polynomial.X := by
  rfl

theorem rawBivarVal_coeff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (ψ : RawAlgBivar) (i : ℕ) :
    (rawBivarVal ι ψ).coeff i = rawPolyVal ι (ψ.getD i []) := by
  induction ψ generalizing i with
  | nil => simp [rawBivarVal_nil, rawPolyVal_nil]
  | cons c t ih =>
    cases i with
    | zero => simp [rawBivarVal_cons]
    | succ i => simp [rawBivarVal_cons, ih]

/-- Bivariate subtraction in `(ℚ[Y]/(P))[T][χ]`. -/
noncomputable def rawBivarSub (P : RawAlgElem) (ψ φ : RawAlgBivar) : RawAlgBivar :=
  (List.range (max ψ.length φ.length)).map fun i =>
    rawPolySub P (ψ.getD i []) (φ.getD i [])

/-- Zero test in `(ℚ[Y]/(P))[T][χ]`. -/
noncomputable def rawBivarIsZero (P : RawAlgElem) (ψ : RawAlgBivar) : Bool :=
  ψ.all fun c => rawPolyIsZero P c

/-- Specialization `ψ(n, χ) ∈ (ℚ[Y]/(P))[χ]` at natural number `T = n`. -/
noncomputable def rawBivarEvalNat (P : RawAlgElem) (ψ : RawAlgBivar) (n : ℕ) : RawAlgPoly :=
  ψ.map fun c => rawPolyEvalNat P c n

/-- Conservative `T`-degree upper bound for `ψ ∈ (ℚ[Y]/(P))[T][χ]`. -/
def rawBivarDegBound (ψ : RawAlgBivar) : ℕ :=
  ψ.foldl (fun acc c => max acc c.length) 0

/-- Interpolate the `j`-th `χ`-coefficient polynomial in `(ℚ[Y]/(P))[T]` using rational Lagrange
basis polynomials `lagrangeBasis effectiveRat B k ∈ ℚ[T]`. -/
noncomputable def rawBivarInterpCoeff (P : RawAlgElem) (B : ℕ) (chosen : List RawAlgPoly)
    (j : ℕ) : RawAlgPoly :=
  (List.range (B + 1)).foldr
    (fun k acc =>
      let c := (chosen.getD k []).getD j rawAlgZero
      let term : RawAlgPoly := (lagrangeBasis effectiveRat B k).map fun q =>
        rawAlgScaleRat P q c
      rawPolyAdd P term acc)
    []

/-- Interpolate the unique `Q ∈ (ℚ[Y]/(P))[T][χ]` of `χ`-degree `≤ d` and `T`-degree `≤ B` whose
specialization at `T = k` (`0 ≤ k ≤ B`) is `chosen.getD k []`. -/
noncomputable def rawBivarInterp (P : RawAlgElem) (B d : ℕ) (chosen : List RawAlgPoly) :
    RawAlgBivar :=
  (List.range (d + 1)).map (rawBivarInterpCoeff P B chosen)

/-- One top-down synthetic elimination step at degree `d + s`. -/
noncomputable def rawBivarModStep (P : RawAlgElem) (Q : RawAlgBivar) (d : ℕ)
    (r : RawAlgBivar) (s : ℕ) : RawAlgBivar :=
  let c := r.getD (d + s) []
  let shifted := (List.range s).map (fun _ => ([] : RawAlgPoly)) ++ Q.map (rawPolyMul P c)
  rawBivarSub P r shifted

/-- Top-down synthetic division modulo a monic `Q ∈ (ℚ[Y]/(P))[T][χ]` of exact `χ`-degree `d`. -/
noncomputable def rawBivarModAux (P : RawAlgElem) (Q : RawAlgBivar) (d steps : ℕ)
    (r : RawAlgBivar) : RawAlgBivar :=
  (List.range steps).reverse.foldl (rawBivarModStep P Q d) r

/-- Remainder of `ψ` modulo monic `Q` of exact `χ`-degree `d` in `(ℚ[Y]/(P))[T][χ]`. -/
noncomputable def rawBivarModByMonic (P : RawAlgElem) (ψ Q : RawAlgBivar) (d : ℕ) : RawAlgBivar :=
  rawBivarModAux P Q d (ψ.length - d) ψ

/-- Check whether `ψ : RawAlgBivar` is monic of exact `χ`-degree `s` in `(ℚ[Y]/(P))[T][χ]`. -/
noncomputable def rawBivarIsMonicOfDeg (P : RawAlgElem) (ψ : RawAlgBivar) (s : ℕ) : Bool :=
  rawPolyEqb P (ψ.getD s []) rawPolyOne &&
    (List.range ψ.length).all fun j =>
      if j ≤ s then true else rawPolyIsZero P (ψ.getD j [])

/-- Build the list of degree-`d` subproducts of `roots[k]` for each `0 ≤ k ≤ B`. -/
noncomputable def rawBivarSubLists (P : RawAlgElem) (B : ℕ) (roots : List (List RawAlgElem))
    (d : ℕ) : List (List RawAlgPoly) :=
  (List.range (B + 1)).map fun k =>
    ((listSublists (roots.getD k [])).filter fun sub => sub.length == d).map
      (rawPolyProdLinear P)

/-- Check that no degree-`d` candidate interpolated from `roots` divides `ψ`. -/
noncomputable def rawAbsIrredCheckDeg (P : RawAlgElem) (ψ : RawAlgBivar)
    (roots : List (List RawAlgElem)) (d : ℕ) : Bool :=
  let B := rawBivarDegBound ψ
  (listCartesianProd (rawBivarSubLists P B roots d)).all fun chosen =>
    !(rawBivarIsZero P (rawBivarModByMonic P ψ (rawBivarInterp P B d chosen) d))

/-- Zero-inversion certificate check for absolute irreducibility of `ψ ∈ (ℚ[Y]/(P))[T][χ]` of
`χ`-degree `s ≥ 2` in `ℚ̄(T)[χ]`. -/
noncomputable def rawAbsIrredCheck (P : RawAlgElem) (ψ : RawAlgBivar) (s : ℕ)
    (roots : List (List RawAlgElem)) : Bool :=
  let B := rawBivarDegBound ψ
  decide (2 ≤ s) &&
  rawBivarIsMonicOfDeg P ψ s &&
  (roots.length == B + 1) &&
  (List.range (B + 1)).all (fun k =>
    rawPolyEqb P (rawBivarEvalNat P ψ k) (rawPolyProdLinear P (roots.getD k []))) &&
  ((List.range (s / 2)).map (· + 1)).all (rawAbsIrredCheckDeg P ψ roots)

/-! ### Semantic Lemmas for Bivariate Operations -/

private theorem charZero_of_algebra_rat (k : Type*) [Field k] [Algebra ℚ k] : CharZero k :=
  ⟨fun a b h => by
    have hinj := RingHom.injective (algebraMap ℚ k)
    have hq : (a : ℚ) = (b : ℚ) := hinj (by simpa using h)
    exact_mod_cast hq⟩

theorem rawBivarVal_sub {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (ψ φ : RawAlgBivar) :
    rawBivarVal ι (rawBivarSub P ψ φ) = rawBivarVal ι ψ - rawBivarVal ι φ := by
  ext1; ext1 i
  rw [rawBivarVal_coeff, Polynomial.coeff_sub, rawBivarVal_coeff, rawBivarVal_coeff, rawBivarSub]
  by_cases hi : i < max ψ.length φ.length
  · rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map, List.getElem_range,
      rawPolyVal_sub hP]
  · rw [list_getD_of_le _ _ (by simp; omega), rawPolyVal_nil,
      list_getD_of_le _ _ (by omega), list_getD_of_le _ _ (by omega), rawPolyVal_nil, sub_zero]

theorem rawBivarIsZero_iff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (ψ : RawAlgBivar) :
    rawBivarIsZero P ψ = true ↔ rawBivarVal ι ψ = 0 := by
  rw [rawBivarIsZero, List.all_eq_true]
  constructor
  · intro hall
    ext1; ext1 i
    rw [rawBivarVal_coeff, Polynomial.coeff_zero]
    by_cases hi : i < ψ.length
    · rw [list_getD_of_lt _ _ hi]
      exact (rawPolyIsZero_iff hP ι _).mp (hall ψ[i] (List.getElem_mem hi))
    · rw [list_getD_of_le _ _ (not_lt.mp hi), rawPolyVal_nil]
  · intro h0 c hc
    rw [List.mem_iff_getElem] at hc
    rcases hc with ⟨i, hi, rfl⟩
    rw [rawPolyIsZero_iff hP ι]
    have hcoeff := congrArg (fun f : k[X][X] => f.coeff i) h0
    rwa [rawBivarVal_coeff, list_getD_of_lt _ _ hi, Polynomial.coeff_zero] at hcoeff

theorem rawBivarVal_evalNat {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (ψ : RawAlgBivar) (n : ℕ) :
    rawPolyVal ι (rawBivarEvalNat P ψ n) =
      (rawBivarVal ι ψ).map (Polynomial.evalRingHom (n : k)) := by
  ext i
  rw [rawPolyVal_coeff, Polynomial.coeff_map, Polynomial.coe_evalRingHom, rawBivarVal_coeff,
    rawBivarEvalNat]
  by_cases hi : i < ψ.length
  · rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map,
      list_getD_of_lt _ _ hi, rawPolyVal_evalNat hP]
  · rw [list_getD_of_le _ _ (by simp; omega), list_getD_of_le _ _ (not_lt.mp hi),
      rawAlgVal_zero, rawPolyVal_nil, Polynomial.eval_zero]

theorem rawBivarDegBound_le_of_forall_length_le {ψ : RawAlgBivar} {B : ℕ}
    (h : ∀ c ∈ ψ, c.length ≤ B) : rawBivarDegBound ψ ≤ B := by
  have hfold : ∀ (l : RawAlgBivar) (acc : ℕ), acc ≤ B → (∀ c ∈ l, c.length ≤ B) →
      l.foldl (fun a c => max a c.length) acc ≤ B := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons x t ih =>
      intro acc hacc hl
      dsimp only [List.foldl_cons]
      exact ih _ (max_le hacc (hl x List.mem_cons_self))
        fun c hc => hl c (List.mem_cons_of_mem _ hc)
  exact hfold ψ 0 (Nat.zero_le B) h

theorem rawBivarDegBound_spec {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (ψ : RawAlgBivar) (j : ℕ) :
    ((rawBivarVal ι ψ).coeff j).natDegree ≤ rawBivarDegBound ψ := by
  rw [rawBivarVal_coeff]
  refine le_trans (rawPolyVal_natDegree_le_length ι _) ?_
  have hfold : ∀ (l : RawAlgBivar) (acc : ℕ),
      acc ≤ l.foldl (fun a c => max a c.length) acc ∧
      ∀ c ∈ l, c.length ≤ l.foldl (fun a c => max a c.length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
    | cons x t ih =>
      intro acc
      dsimp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc x.length)
      refine ⟨le_trans (le_max_left _ _) h1, fun c hc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hct
      · exact le_trans (le_max_right _ _) h1
      · exact h2 c hct
  by_cases hj : j < ψ.length
  · rw [list_getD_of_lt _ _ hj]
    exact (hfold ψ 0).2 ψ[j] (List.getElem_mem hj)
  · rw [list_getD_of_le _ _ (not_lt.mp hj)]; simp

theorem rawBivarIsMonicOfDeg_iff {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k) (ψ : RawAlgBivar) (s : ℕ) :
    rawBivarIsMonicOfDeg P ψ s = true ↔
      (rawBivarVal ι ψ).Monic ∧ (rawBivarVal ι ψ).natDegree = s := by
  rw [rawBivarIsMonicOfDeg, Bool.and_eq_true, rawPolyEqb_iff hP ι, rawPolyVal_one,
    List.all_eq_true]
  constructor
  · rintro ⟨hs1, hall⟩
    have hgt : ∀ j, s < j → (rawBivarVal ι ψ).coeff j = 0 := by
      intro j hj
      rw [rawBivarVal_coeff]
      by_cases hlt : j < ψ.length
      · have h1 := hall j (List.mem_range.mpr hlt)
        have hnotle : ¬ j ≤ s := by omega
        simp only [hnotle, ↓reduceIte] at h1
        exact (rawPolyIsZero_iff hP ι _).mp h1
      · rw [list_getD_of_le _ _ (not_lt.mp hlt), rawPolyVal_nil]
    have hdeg : (rawBivarVal ι ψ).natDegree = s := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hgt
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [rawBivarVal_coeff, hs1]; exact one_ne_zero)
    refine ⟨?_, hdeg⟩
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, rawBivarVal_coeff, hs1]
  · rintro ⟨hM, hdeg⟩
    refine ⟨?_, fun j hj => ?_⟩
    · rw [← rawBivarVal_coeff, ← hdeg, ← Polynomial.leadingCoeff, hM.leadingCoeff]
    · by_cases hle : j ≤ s
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        rw [rawPolyIsZero_iff hP ι, ← rawBivarVal_coeff]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private theorem poly_eq_of_eval_nat {k : Type*} [Field k] [Algebra ℚ k]
    {B : ℕ} {P Q : k[X]} (hP : P.natDegree ≤ B) (hQ : Q.natDegree ≤ B)
    (heval : ∀ r ≤ B, P.eval (r : k) = Q.eval (r : k)) : P = Q := by
  classical
  have : CharZero k := charZero_of_algebra_rat k
  by_contra hne
  let R : k[X] := P - Q
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hne
  have hRdeg : R.natDegree ≤ B := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hP hQ)
  let S : Finset k := (Finset.range (B + 1)).image (Nat.cast : ℕ → k)
  have hScard : S.card = B + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hSsub : S.val ≤ R.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨r, hr, rfl⟩
    have hlt := Finset.mem_range.mp hr
    rw [Polynomial.mem_roots hR0, Polynomial.IsRoot, Polynomial.eval_sub,
      heval r (by omega), sub_self]
  have h1 : S.card ≤ R.roots.card := Multiset.card_le_card hSsub
  have h2 : R.roots.card ≤ R.natDegree := Polynomial.card_roots' R
  omega

private theorem rawPolyVal_scaleRat_list {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (q_poly : List effectiveRat.Code) (c : RawAlgElem) :
    rawPolyVal ι (q_poly.map fun q => rawAlgScaleRat P q c) =
      Polynomial.C (rawAlgVal ι c) * (polyVal effectiveRat q_poly).map (algebraMap ℚ k) := by
  ext i
  rw [rawPolyVal_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map, polyVal_coeff]
  by_cases hi : i < q_poly.length
  · rw [list_getD_of_lt _ _ (by simp [hi]), List.getElem_map, list_getD_of_lt _ _ hi,
      rawAlgVal_scaleRat hP, mul_comm]
  · rw [list_getD_of_le _ _ (by simp; omega), list_getD_of_le _ _ (not_lt.mp hi),
      rawAlgVal_zero, effectiveRat.val_zero, map_zero, mul_zero]

private theorem rawPolyVal_interpCoeff_sum {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (B : ℕ) (chosen : List RawAlgPoly) (j : ℕ) :
    rawPolyVal ι (rawBivarInterpCoeff P B chosen j) =
      ((List.range (B + 1)).map fun m =>
        Polynomial.C (rawAlgVal ι ((chosen.getD m []).getD j rawAlgZero)) *
          (polyVal effectiveRat (lagrangeBasis effectiveRat B m)).map (algebraMap ℚ k)).sum := by
  rw [rawBivarInterpCoeff]
  suffices ∀ l : List ℕ,
      rawPolyVal ι (l.foldr
        (fun m acc =>
          let c := (chosen.getD m []).getD j rawAlgZero
          let term : RawAlgPoly := (lagrangeBasis effectiveRat B m).map fun q =>
            rawAlgScaleRat P q c
          rawPolyAdd P term acc) []) =
        (l.map fun m =>
          Polynomial.C (rawAlgVal ι ((chosen.getD m []).getD j rawAlgZero)) *
            (polyVal effectiveRat (lagrangeBasis effectiveRat B m)).map (algebraMap ℚ k)).sum from
    this (List.range (B + 1))
  intro l
  induction l with
  | nil => simp [rawPolyVal_nil]
  | cons m t ih =>
    rw [List.foldr_cons, rawPolyVal_add hP, rawPolyVal_scaleRat_list hP, ih,
      List.map_cons, List.sum_cons]

private theorem eval_interpCoeff_nat {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (B : ℕ) (chosen : List RawAlgPoly) (j : ℕ) {r : ℕ} (hr : r ≤ B) :
    (rawPolyVal ι (rawBivarInterpCoeff P B chosen j)).eval (r : k) =
      rawAlgVal ι ((chosen.getD r []).getD j rawAlgZero) := by
  rw [rawPolyVal_interpCoeff_sum hP]
  have heval_sum : ∀ (ls : List k[X]), (ls.sum).eval (r : k) =
      (ls.map fun p => p.eval (r : k)).sum := by
    intro ls
    induction ls with
    | nil => simp
    | cons p t ih => simp [ih]
  rw [heval_sum]
  have hcomp : ∀ (l : List ℕ),
      ((l.map fun m =>
        Polynomial.C (rawAlgVal ι ((chosen.getD m []).getD j rawAlgZero)) *
          (polyVal effectiveRat (lagrangeBasis effectiveRat B m)).map (algebraMap ℚ k)).map
        fun p => p.eval (r : k)) =
      l.map fun m =>
        if r = m then rawAlgVal ι ((chosen.getD m []).getD j rawAlgZero) else 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons m t ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, ih]
      congr 1
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      have hev : ((polyVal effectiveRat (lagrangeBasis effectiveRat B m)).map
          (algebraMap ℚ k)).eval (r : k) =
          algebraMap ℚ k
            ((polyVal effectiveRat (lagrangeBasis effectiveRat B m)).eval (r : ℚ)) := by
        rw [← map_natCast (algebraMap ℚ k) r, Polynomial.eval_map_apply]
      rw [hev, lagrangeBasis_eval effectiveRat hr]
      split_ifs <;> simp
  rw [hcomp]
  have hkr : ∀ (n : ℕ), r < n →
      ((List.range n).map fun m =>
        if r = m then rawAlgVal ι ((chosen.getD m []).getD j rawAlgZero) else 0).sum =
        rawAlgVal ι ((chosen.getD r []).getD j rawAlgZero) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      by_cases hrn : r = n
      · subst hrn
        have hz : ((List.range r).map fun m =>
            if r = m then rawAlgVal ι ((chosen.getD m []).getD j rawAlgZero) else 0).sum = 0 :=
          List.sum_eq_zero fun x hx => by
            rw [List.mem_map] at hx; rcases hx with ⟨m, hm, rfl⟩
            have hlt := List.mem_range.mp hm
            have hne : r ≠ m := by omega
            simp only [hne, ↓reduceIte]
        rw [hz, zero_add]
        simp only [↓reduceIte]
      · rw [ih (by omega)]
        simp only [hrn, ↓reduceIte, add_zero]
  exact hkr (B + 1) (by omega)

private theorem natDegree_interpCoeff_le {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (B : ℕ) (chosen : List RawAlgPoly) (j : ℕ) :
    (rawPolyVal ι (rawBivarInterpCoeff P B chosen j)).natDegree ≤ B := by
  rw [rawPolyVal_interpCoeff_sum hP]
  suffices ∀ l : List ℕ, (∀ m ∈ l, m ≤ B) →
      ((l.map fun m =>
        Polynomial.C (rawAlgVal ι ((chosen.getD m []).getD j rawAlgZero)) *
          (polyVal effectiveRat (lagrangeBasis effectiveRat B m)).map
            (algebraMap ℚ k)).sum).natDegree ≤ B from
    this (List.range (B + 1)) fun m hm => by have := List.mem_range.mp hm; omega
  intro l hl
  induction l with
  | nil => simp
  | cons m t ih =>
    rw [List.map_cons, List.sum_cons]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      exact le_trans Polynomial.natDegree_map_le
        (natDegree_lagrangeBasis_le effectiveRat (hl m List.mem_cons_self))
    · exact ih fun r hr => hl r (List.mem_cons_of_mem _ hr)

/-- Semantic characterization of `rawBivarInterp`. -/
theorem rawBivarVal_interp_eq {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    {B d : ℕ} {chosen : List RawAlgPoly} {A : k[X][X]}
    (hAdeg : A.natDegree ≤ d) (hAB : ∀ j, (A.coeff j).natDegree ≤ B)
    (hAeval : ∀ m ≤ B, A.map (Polynomial.evalRingHom (m : k)) =
      rawPolyVal ι (chosen.getD m [])) :
    rawBivarVal ι (rawBivarInterp P B d chosen) = A := by
  ext1; ext1 j
  rw [rawBivarVal_coeff, rawBivarInterp]
  by_cases hj : j < d + 1
  · rw [list_getD_of_lt _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    refine poly_eq_of_eval_nat (natDegree_interpCoeff_le hP ι B chosen j) (hAB j) fun r hr => ?_
    rw [eval_interpCoeff_nat hP ι B chosen j hr]
    have hAe := congrArg (fun p : k[X] => p.coeff j) (hAeval r hr)
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, rawPolyVal_coeff] at hAe
    exact hAe.symm
  · rw [list_getD_of_le _ _ (by simp; omega), rawPolyVal_nil]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Correctness of top-down synthetic division modulo a monic bivariate polynomial `Q` of exact
`χ`-degree `d`. -/
theorem rawBivarModAux_spec {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : polyVal effectiveRat P ≠ 0)
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    {Q : RawAlgBivar} {d : ℕ}
    (hQM : (rawBivarVal ι Q).Monic) (hQdeg : (rawBivarVal ι Q).natDegree = d)
    (steps : ℕ) (r : RawAlgBivar)
    (hr : ∀ j, d + steps ≤ j → (rawBivarVal ι r).coeff j = 0) :
    (∃ q : k[X][X], rawBivarVal ι r =
        rawBivarVal ι Q * q + rawBivarVal ι (rawBivarModAux P Q d steps r)) ∧
      (∀ j, d ≤ j → (rawBivarVal ι (rawBivarModAux P Q d steps r)).coeff j = 0) := by
  induction steps generalizing r with
  | zero =>
    refine ⟨⟨0, by simp [rawBivarModAux]⟩, fun j hj => hr j (by omega)⟩
  | succ steps ih =>
    have hunfold : rawBivarModAux P Q d (steps + 1) r =
        rawBivarModAux P Q d steps (rawBivarModStep P Q d r steps) := by
      simp [rawBivarModAux, List.range_succ]
    rw [hunfold]
    set c := r.getD (d + steps) []
    set shifted := (List.range steps).map (fun _ => ([] : RawAlgPoly)) ++ Q.map (rawPolyMul P c)
    have hshifted_val : rawBivarVal ι shifted =
        rawBivarVal ι Q * (Polynomial.C (rawPolyVal ι c) * Polynomial.X ^ steps) := by
      have hrep : ∀ (n : ℕ) (l : RawAlgBivar),
          rawBivarVal ι ((List.range n).map (fun _ => ([] : RawAlgPoly)) ++ l) =
            rawBivarVal ι l * Polynomial.X ^ n := by
        intro n l
        induction n with
        | zero => simp
        | succ n ihn =>
          have hmap_succ : (List.range (n + 1)).map (fun _ => ([] : RawAlgPoly)) =
              ([] : RawAlgPoly) :: (List.range n).map (fun _ => ([] : RawAlgPoly)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
          rw [hmap_succ, List.cons_append, rawBivarVal_cons, rawPolyVal_nil, map_zero,
            zero_add, ihn, pow_succ, mul_assoc]
      have hmap : ∀ (l : RawAlgBivar),
          rawBivarVal ι (l.map (rawPolyMul P c)) =
            Polynomial.C (rawPolyVal ι c) * rawBivarVal ι l := by
        intro l
        induction l with
        | nil => simp [rawBivarVal_nil]
        | cons a t iht =>
          rw [List.map_cons, rawBivarVal_cons, rawBivarVal_cons, iht, rawPolyVal_mul hP,
            map_mul, mul_add, mul_assoc]
      rw [hrep, hmap]
      ring
    set r' := rawBivarModStep P Q d r steps
    have hr'_val : rawBivarVal ι r' =
        rawBivarVal ι r - rawBivarVal ι Q *
          (Polynomial.C (rawPolyVal ι c) * Polynomial.X ^ steps) := by
      rw [show r' = rawBivarSub P r shifted from rfl, rawBivarVal_sub hP, hshifted_val]
    have hr'_zero : ∀ j, d + steps ≤ j → (rawBivarVal ι r').coeff j = 0 := by
      intro j hj
      rw [hr'_val, Polynomial.coeff_sub]
      have hterm_coeff : (rawBivarVal ι Q *
          (Polynomial.C (rawPolyVal ι c) * Polynomial.X ^ steps)).coeff j =
          rawPolyVal ι c * (rawBivarVal ι Q).coeff (j - steps) := by
        have h1 : rawBivarVal ι Q * (Polynomial.C (rawPolyVal ι c) * Polynomial.X ^ steps) =
            (Polynomial.C (rawPolyVal ι c) * rawBivarVal ι Q) * Polynomial.X ^ steps := by ring
        rw [h1, Polynomial.coeff_mul_X_pow']
        have hge : steps ≤ j := by omega
        simp only [hge, ↓reduceIte, Polynomial.coeff_C_mul]
      rw [hterm_coeff]
      by_cases hjeq : j = d + steps
      · subst hjeq
        have hsub : d + steps - steps = d := by omega
        have hQcoeff_d : (rawBivarVal ι Q).coeff d = 1 := by
          rw [← hQdeg, ← Polynomial.leadingCoeff, hQM.leadingCoeff]
        rw [hsub, hQcoeff_d, mul_one, rawBivarVal_coeff, sub_self]
      · have hgt : d + steps + 1 ≤ j := by omega
        rw [hr j hgt, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, sub_zero]
    obtain ⟨⟨q, hq⟩, hrem⟩ := ih r' hr'_zero
    refine ⟨⟨Polynomial.C (rawPolyVal ι c) * Polynomial.X ^ steps + q, ?_⟩, hrem⟩
    rw [mul_add, add_assoc, ← hq, hr'_val, add_sub_cancel]

private theorem natDegree_prod_linear {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    (l : List RawAlgElem) :
    ((l.map fun α => Polynomial.X - Polynomial.C (rawAlgVal ι α)).prod).natDegree = l.length := by
  induction l with
  | nil => simp
  | cons α t iht =>
    rw [List.map_cons, List.prod_cons, Polynomial.natDegree_mul
      (Polynomial.monic_X_sub_C _).ne_zero
      (list_prod_monic fun r hr => by
        rw [List.mem_map] at hr; rcases hr with ⟨β, _, rfl⟩
        exact Polynomial.monic_X_sub_C _).ne_zero,
      Polynomial.natDegree_X_sub_C, iht, List.length_cons, add_comm]

private theorem getElem_rawBivarSubLists (P : RawAlgElem) (B : ℕ)
    (roots : List (List RawAlgElem)) (d i : ℕ)
    (hi : i < (rawBivarSubLists P B roots d).length) :
    (rawBivarSubLists P B roots d)[i] =
      ((listSublists (roots.getD i [])).filter fun sub => sub.length == d).map
        (rawPolyProdLinear P) := by
  simp only [rawBivarSubLists, List.getElem_map, List.getElem_range]

/-- **Soundness of `rawAbsIrredCheck`**: if `P ∈ ℚ[Y]` is irreducible and
`rawAbsIrredCheck P ψ s roots = true`, then for EVERY `ℚ`-embedding
`ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k` into any `ℚ`-field `k`,
`(rawBivarVal ι ψ).map (algebraMap k[X] (RatFunc k))` is irreducible in `k(T)[χ]`. -/
theorem rawAbsIrredCheck_sound {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    {ψ : RawAlgBivar} {s : ℕ} {roots : List (List RawAlgElem)}
    (hchk : rawAbsIrredCheck P ψ s roots = true) :
    (rawBivarVal ι ψ).Monic ∧ (rawBivarVal ι ψ).natDegree = s ∧
      Irreducible ((rawBivarVal ι ψ).map (algebraMap k[X] (RatFunc k))) := by
  have : CharZero k := charZero_of_algebra_rat k
  unfold rawAbsIrredCheck at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hs2, hmonic⟩, hroots_len⟩, hsplit⟩, hnofac⟩
  obtain ⟨hψM, hψdeg⟩ := (rawBivarIsMonicOfDeg_iff hP ι ψ s).mp hmonic
  refine ⟨hψM, hψdeg, ?_⟩
  set B := rawBivarDegBound ψ
  let L : ℕ → List k[X] := fun m =>
    (roots.getD m []).map fun α => Polynomial.X - Polynomial.C (rawAlgVal ι α)
  have hL_irred : ∀ m ≤ B, ∀ p ∈ L m, p.Monic ∧ Irreducible p := by
    intro m _ p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨α, _, rfl⟩
    exact ⟨Polynomial.monic_X_sub_C _, Polynomial.irreducible_X_sub_C _⟩
  have hL_prod : ∀ m ≤ B, (L m).prod =
      (rawBivarVal ι ψ).map (Polynomial.evalRingHom (m : k)) := by
    intro m hm
    have hs := (rawPolyEqb_iff hP ι _ _).mp (hsplit m (List.mem_range.mpr (by omega)))
    rw [rawBivarVal_evalNat hP.ne_zero, rawPolyVal_prodLinear hP.ne_zero] at hs
    exact hs.symm
  rw [bivar_monic_irred_iff hψM hψdeg hs2 (rawBivarDegBound_spec ι ψ) L hL_irred hL_prod]
  rintro ⟨d, hd1, hdhalf, A, hAM, hAdeg, hAB, hAeval, hAdvd⟩
  have hsub_exists : ∀ m ≤ B, ∃ sc : List RawAlgElem,
      sc.Sublist (roots.getD m []) ∧ sc.length = d ∧
      A.map (Polynomial.evalRingHom (m : k)) = rawPolyVal ι (rawPolyProdLinear P sc) := by
    intro m hm
    obtain ⟨sm, hsm_sub, hsm_eq⟩ := hAeval m hm
    obtain ⟨sc, hsc_sub, hsc_map⟩ := list_sublist_map_lift
      (fun α => Polynomial.X - Polynomial.C (rawAlgVal ι α)) hsm_sub
    have hlen : sc.length = d := by
      have h1 := congrArg Polynomial.natDegree hsm_eq
      rw [← hsc_map, natDegree_prod_linear, hAM.natDegree_map, hAdeg] at h1
      exact h1.symm
    exact ⟨sc, hsc_sub, hlen, by rw [hsm_eq, ← hsc_map, rawPolyVal_prodLinear hP.ne_zero]⟩
  choose scFun hsc_sub hsc_len hsc_eq using hsub_exists
  let chosen : List RawAlgPoly := (List.range (B + 1)).map fun m =>
    if hm : m ≤ B then rawPolyProdLinear P (scFun m hm) else []
  have hchosen_mem : chosen ∈ listCartesianProd (rawBivarSubLists P B roots d) := by
    rw [mem_listCartesianProd]
    refine ⟨by simp [chosen, rawBivarSubLists], fun i hi => ?_⟩
    rw [getElem_rawBivarSubLists P B roots d i hi]
    simp only [rawBivarSubLists, List.length_map, List.length_range] at hi
    have hle : i ≤ B := by omega
    simp only [chosen, List.getElem_map, List.getElem_range, hle, ↓reduceDIte, List.mem_map,
      List.mem_filter, mem_listSublists, beq_iff_eq]
    exact ⟨scFun i hle, ⟨hsc_sub i hle, hsc_len i hle⟩, rfl⟩
  have hQ_eq : rawBivarVal ι (rawBivarInterp P B d chosen) = A := by
    refine rawBivarVal_interp_eq hP.ne_zero ι (le_of_eq hAdeg) hAB fun m hm => ?_
    rw [list_getD_of_lt _ _ (by simp [chosen]; omega)]
    simp only [chosen, List.getElem_map, List.getElem_range, hm, ↓reduceDIte]
    exact hsc_eq m hm
  have hdeg_check := hnofac d (List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by omega⟩)
  unfold rawAbsIrredCheckDeg at hdeg_check
  rw [List.all_eq_true] at hdeg_check
  have hrem_false : rawBivarIsZero P (rawBivarModByMonic P ψ (rawBivarInterp P B d chosen) d) =
      false := by
    have h1 := hdeg_check chosen hchosen_mem
    simpa [Bool.not_eq_true'] using h1
  set Q := rawBivarInterp P B d chosen
  have hQM : (rawBivarVal ι Q).Monic := hQ_eq.symm ▸ hAM
  have hQdeg : (rawBivarVal ι Q).natDegree = d := hQ_eq.symm ▸ hAdeg
  have hψ_le_len : ∀ j, d + (ψ.length - d) ≤ j → (rawBivarVal ι ψ).coeff j = 0 := by
    intro j hj
    rw [rawBivarVal_coeff, list_getD_of_le _ _ (by omega), rawPolyVal_nil]
  obtain ⟨⟨q, hq⟩, hrem_deg⟩ :=
    rawBivarModAux_spec hP.ne_zero ι hQM hQdeg (ψ.length - d) ψ hψ_le_len
  set rem := rawBivarVal ι (rawBivarModByMonic P ψ Q d)
  have hrem_dvd : A.map (algebraMap k[X] (RatFunc k)) ∣ rem.map (algebraMap k[X] (RatFunc k)) := by
    have hrem_eq : rem = rawBivarVal ι ψ - A * q := by
      have : rawBivarVal ι ψ = A * q + rem := hQ_eq ▸ hq
      exact eq_sub_of_add_eq' this.symm
    rw [hrem_eq, Polynomial.map_sub, Polynomial.map_mul]
    exact dvd_sub hAdvd (dvd_mul_right _ _)
  have hrem0 : rem = 0 := by
    by_contra hne
    have hmap_ne : rem.map (algebraMap k[X] (RatFunc k)) ≠ 0 := by
      rwa [ne_eq, Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective k)]
    have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hmap_ne
    rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k),
      Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k), hAdeg] at hle
    have hlt : rem.natDegree < d := by
      by_contra hge
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
      rw [Polynomial.leadingCoeff] at hlc
      exact hlc (hrem_deg rem.natDegree (by omega))
    omega
  have htrue : rawBivarIsZero P (rawBivarModByMonic P ψ Q d) = true :=
    (rawBivarIsZero_iff hP ι _).mpr hrem0
  exact Bool.false_ne_true (hrem_false.symm.trans htrue)

/-- **Completeness of `rawAbsIrredCheck`**: if `P ∈ ℚ[Y]` is irreducible, `ι : AdjoinRoot P →ₐ k`,
`ψ` is monic of `χ`-degree `s ≥ 2` and irreducible in `k(T)[χ]`, and `roots` records a splitting of
`ψ(m, χ)` over `ℚ[Y]/(P)` for every `0 ≤ m ≤ rawBivarDegBound ψ`, then
`rawAbsIrredCheck P ψ s roots = true`. -/
theorem rawAbsIrredCheck_complete {k : Type*} [Field k] [Algebra ℚ k]
    {P : RawAlgElem} (hP : Irreducible (polyVal effectiveRat P))
    (ι : AdjoinRoot (polyVal effectiveRat P) →ₐ[ℚ] k)
    {ψ : RawAlgBivar} {s : ℕ} {roots : List (List RawAlgElem)}
    (hs2 : 2 ≤ s)
    (hψM : (rawBivarVal ι ψ).Monic) (hψdeg : (rawBivarVal ι ψ).natDegree = s)
    (hψ_irred : Irreducible ((rawBivarVal ι ψ).map (algebraMap k[X] (RatFunc k))))
    (hroots_len : roots.length = rawBivarDegBound ψ + 1)
    (hsplit : ∀ m ≤ rawBivarDegBound ψ,
      (rawBivarVal ι ψ).map (Polynomial.evalRingHom (m : k)) =
        ((roots.getD m []).map fun α => Polynomial.X - Polynomial.C (rawAlgVal ι α)).prod) :
    rawAbsIrredCheck P ψ s roots = true := by
  unfold rawAbsIrredCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hs2, (rawBivarIsMonicOfDeg_iff hP ι ψ s).mpr ⟨hψM, hψdeg⟩⟩, hroots_len⟩, ?_⟩, ?_⟩
  · intro m hm
    have hle : m ≤ rawBivarDegBound ψ := by have := List.mem_range.mp hm; omega
    rw [rawPolyEqb_iff hP ι, rawBivarVal_evalNat hP.ne_zero, rawPolyVal_prodLinear hP.ne_zero]
    exact hsplit m hle
  · intro d hd
    rw [List.mem_map] at hd
    rcases hd with ⟨d', hd', rfl⟩
    have hd_lt := List.mem_range.mp hd'
    unfold rawAbsIrredCheckDeg
    rw [List.all_eq_true]
    intro chosen hchosen
    simp only [Bool.not_eq_true']
    set B := rawBivarDegBound ψ
    set Q := rawBivarInterp P B (d' + 1) chosen
    have hchosen_len_elem : chosen.length = B + 1 ∧
        ∀ m ≤ B, (rawPolyVal ι (chosen.getD m [])).Monic ∧
          (rawPolyVal ι (chosen.getD m [])).natDegree = d' + 1 := by
      rw [mem_listCartesianProd] at hchosen
      rcases hchosen with ⟨hlen, hmem⟩
      simp only [rawBivarSubLists, List.length_map, List.length_range] at hlen
      refine ⟨hlen, fun m hm => ?_⟩
      have hm_lt : m < (rawBivarSubLists P B roots (d' + 1)).length := by
        simp only [rawBivarSubLists, List.length_map, List.length_range]; omega
      have h1 := hmem m hm_lt
      rw [getElem_rawBivarSubLists P B roots (d' + 1) m hm_lt, List.mem_map] at h1
      rcases h1 with ⟨sub, hsub, hsub_eq⟩
      rw [List.mem_filter, beq_iff_eq] at hsub
      rw [list_getD_of_lt _ _ (by omega), ← hsub_eq, rawPolyVal_prodLinear hP.ne_zero]
      have hmon : ((sub.map fun α => Polynomial.X - Polynomial.C (rawAlgVal ι α)).prod).Monic :=
        list_prod_monic fun r hr => by
          rw [List.mem_map] at hr; rcases hr with ⟨α, _, rfl⟩; exact Polynomial.monic_X_sub_C _
      exact ⟨hmon, by rw [natDegree_prod_linear, hsub.2]⟩
    have hQ_coeff_gt : ∀ j, d' + 1 < j → (rawBivarVal ι Q).coeff j = 0 := by
      intro j hj
      rw [rawBivarVal_coeff, show Q = rawBivarInterp P B (d' + 1) chosen from rfl,
        rawBivarInterp, list_getD_of_le _ _ (by simp; omega), rawPolyVal_nil]
    have hQ_lead : (rawBivarVal ι Q).coeff (d' + 1) = 1 := by
      rw [rawBivarVal_coeff, show Q = rawBivarInterp P B (d' + 1) chosen from rfl,
        rawBivarInterp, list_getD_of_lt _ _ (by simp), List.getElem_map, List.getElem_range]
      refine poly_eq_of_eval_nat (natDegree_interpCoeff_le hP.ne_zero ι B chosen (d' + 1))
        (by simp) fun r hr => ?_
      rw [eval_interpCoeff_nat hP.ne_zero ι B chosen (d' + 1) hr, Polynomial.eval_one]
      obtain ⟨hM_r, hdeg_r⟩ := hchosen_len_elem.2 r hr
      rw [← rawPolyVal_coeff, ← hdeg_r, ← Polynomial.leadingCoeff, hM_r.leadingCoeff]
    have hQdeg : (rawBivarVal ι Q).natDegree = d' + 1 := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; exact hQ_coeff_gt
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hQ_lead]; exact one_ne_zero)
    have hQM : (rawBivarVal ι Q).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hQdeg, hQ_lead]
    rw [Bool.eq_false_iff]
    intro hrem_z
    have hrem0 : rawBivarVal ι (rawBivarModByMonic P ψ Q (d' + 1)) = 0 :=
      (rawBivarIsZero_iff hP ι _).mp hrem_z
    have hψ_le_len : ∀ j, (d' + 1) + (ψ.length - (d' + 1)) ≤ j →
        (rawBivarVal ι ψ).coeff j = 0 := by
      intro j hj
      rw [rawBivarVal_coeff, list_getD_of_le _ _ (by omega), rawPolyVal_nil]
    obtain ⟨⟨q, hq⟩, _⟩ :=
      rawBivarModAux_spec hP.ne_zero ι hQM hQdeg (ψ.length - (d' + 1)) ψ hψ_le_len
    rw [show rawBivarModAux P Q (d' + 1) (ψ.length - (d' + 1)) ψ =
      rawBivarModByMonic P ψ Q (d' + 1) from rfl, hrem0, add_zero] at hq
    have hmap_eq : (rawBivarVal ι ψ).map (algebraMap k[X] (RatFunc k)) =
        (rawBivarVal ι Q).map (algebraMap k[X] (RatFunc k)) *
          q.map (algebraMap k[X] (RatFunc k)) := by
      rw [hq, Polynomial.map_mul]
    have hQ_nu : ¬ IsUnit ((rawBivarVal ι Q).map (algebraMap k[X] (RatFunc k))) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k), hQdeg] at this
      omega
    have hq_u : IsUnit (q.map (algebraMap k[X] (RatFunc k))) :=
      (hψ_irred.isUnit_or_isUnit hmap_eq).resolve_left hQ_nu
    have hq_deg : (q.map (algebraMap k[X] (RatFunc k))).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hq_u
    have hQ_ne : (rawBivarVal ι Q).map (algebraMap k[X] (RatFunc k)) ≠ 0 := by
      rw [ne_eq, Polynomial.map_eq_zero_iff (RatFunc.algebraMap_injective k)]
      exact hQM.ne_zero
    have hdeg := congrArg Polynomial.natDegree hmap_eq
    rw [Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k), hψdeg,
      Polynomial.natDegree_mul hQ_ne hq_u.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective k),
      hQdeg, hq_deg, add_zero] at hdeg
    omega

/-! ### Modular Computability Proofs for Bivariate Operations and `rawAbsIrredCheck` -/

private theorem comp_rawBivarSub_aux {E : Type} [Primcodable E]
    (pSub : E → List E → List E → List E)
    (hpSub : Computable fun t : E × List E × List E => pSub t.1 t.2.1 t.2.2) :
    Computable fun t : E × List (List E) × List (List E) =>
      (List.range (max t.2.1.length t.2.2.length)).map fun i =>
        pSub t.1 (t.2.1.getD i []) (t.2.2.getD i []) := by
  have hlen : Computable fun t : E × List (List E) × List (List E) =>
      max t.2.1.length t.2.2.length :=
    Primrec.nat_max.to_comp.comp
      (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
  have helem : Computable₂ fun (t : E × List (List E) × List (List E)) (i : ℕ) =>
      pSub t.1 (t.2.1.getD i []) (t.2.2.getD i []) :=
    hpSub.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair
        ((Primrec.list_getD ([] : List E)).to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd)
        ((Primrec.list_getD ([] : List E)).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)))
  exact computable_list_map (Primrec.list_range.to_comp.comp hlen) helem

private theorem comp_rawBivarIsZero_aux {E : Type} [Primcodable E]
    (pIsZ : E → List E → Bool) (hpIsZ : Computable₂ pIsZ) :
    Computable₂ fun (P : E) (ψ : List (List E)) => ψ.all (pIsZ P) :=
  computable_list_all Computable.snd
    (hpIsZ.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂

private theorem comp_rawBivarEvalNat_aux {E : Type} [Primcodable E]
    (pEval : E → List E → ℕ → E)
    (hpEval : Computable fun t : E × List E × ℕ => pEval t.1 t.2.1 t.2.2) :
    Computable fun t : E × List (List E) × ℕ =>
      t.2.1.map fun c => pEval t.1 c t.2.2 :=
  computable_list_map (Computable.fst.comp Computable.snd)
    (hpEval.comp (Computable.pair (Computable.fst.comp Computable.fst)
      (Computable.pair Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst))))).to₂

private theorem comp_rawBivarDegBound_aux {E : Type} [Primcodable E] :
    Computable fun ψ : List (List E) => ψ.foldl (fun acc c => max acc c.length) 0 :=
  computable_list_foldl Computable.id (Computable.const 0)
    (Primrec.nat_max.to_comp.comp (Computable.fst.comp Computable.snd)
      (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))).to₂

private theorem comp_scaleRatBasis_aux {C E : Type} [Primcodable C] [Primcodable E]
    (scRat : E → C → E → E) (hscRat : Computable fun t : E × C × E => scRat t.1 t.2.1 t.2.2) :
    Computable fun t : (E × E) × List C => t.2.map fun q => scRat t.1.1 q t.1.2 :=
  computable_list_map Computable.snd
    (hscRat.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (Computable.pair Computable.snd
        (Computable.snd.comp (Computable.fst.comp Computable.fst))))).to₂

private theorem comp_rawBivarInterpCoeff_gen {α C E : Type}
    [Primcodable α] [Primcodable C] [Primcodable E]
    (zeroE : E) (fP : α → E) (fB : α → ℕ) (fch : α → List (List E)) (fj : α → ℕ)
    (hfP : Computable fP) (hfB : Computable fB) (hfch : Computable fch) (hfj : Computable fj)
    (lBasis : ℕ → ℕ → List C) (hlBasis : Computable₂ lBasis)
    (scRat : E → C → E → E) (hscRat : Computable fun t : E × C × E => scRat t.1 t.2.1 t.2.2)
    (pAdd : E → List E → List E → List E)
    (hpAdd : Computable fun t : E × List E × List E => pAdd t.1 t.2.1 t.2.2) :
    Computable fun a : α =>
      (List.range (fB a + 1)).foldr
        (fun k acc =>
          pAdd (fP a)
            ((lBasis (fB a) k).map fun q => scRat (fP a) q (((fch a).getD k []).getD (fj a) zeroE))
            acc)
        [] := by
  have hsc := @comp_scaleRatBasis_aux C E _ _ scRat hscRat
  have hstep : Computable fun p : α × (ℕ × List E) =>
      pAdd (fP p.1)
        ((lBasis (fB p.1) p.2.1).map fun q =>
          scRat (fP p.1) q (((fch p.1).getD p.2.1 []).getD (fj p.1) zeroE))
        p.2.2 := by
    have haP := hfP.comp (Computable.fst (α := α) (β := ℕ × List E))
    have haB := hfB.comp (Computable.fst (α := α) (β := ℕ × List E))
    have hach := hfch.comp (Computable.fst (α := α) (β := ℕ × List E))
    have haj := hfj.comp (Computable.fst (α := α) (β := ℕ × List E))
    have hk := Computable.fst.comp (Computable.snd (α := α) (β := ℕ × List E))
    have hacc := Computable.snd.comp (Computable.snd (α := α) (β := ℕ × List E))
    have hc := (Primrec.list_getD zeroE).to_comp.comp
      ((Primrec.list_getD ([] : List E)).to_comp.comp hach hk) haj
    have hterm := hsc.comp (Computable.pair (Computable.pair haP hc) (hlBasis.comp haB hk))
    exact hpAdd.comp (Computable.pair haP (Computable.pair hterm hacc))
  exact computable_list_foldr
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hfB))
    (Computable.const ([] : List E)) hstep.to₂

private theorem comp_rawBivarInterp_aux {E : Type} [Primcodable E]
    (iCoeff : E → ℕ → List (List E) → ℕ → List E)
    (hiCoeff : Computable fun s : (E × ℕ × List (List E)) × ℕ => iCoeff s.1.1 s.1.2.1 s.1.2.2 s.2) :
    Computable fun t : E × ℕ × ℕ × List (List E) =>
      (List.range (t.2.2.1 + 1)).map (iCoeff t.1 t.2.1 t.2.2.2) :=
  computable_list_map
    (Primrec.list_range.to_comp.comp
      (Primrec.succ.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))))
    (hiCoeff.comp (Computable.pair
      (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst))
          (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))))
      Computable.snd)).to₂

private theorem comp_rawBivarModStep_gen {α E : Type} [Primcodable α] [Primcodable E]
    (fP : α → E) (fQ : α → List (List E)) (fd : α → ℕ)
    (hfP : Computable fP) (hfQ : Computable fQ) (hfd : Computable fd)
    (pMul : E → List E → List E → List E)
    (hpMul : Computable fun t : E × List E × List E => pMul t.1 t.2.1 t.2.2)
    (bSub : E → List (List E) → List (List E) → List (List E))
    (hbSub : Computable fun t : E × List (List E) × List (List E) => bSub t.1 t.2.1 t.2.2) :
    Computable fun p : α × (List (List E) × ℕ) =>
      let c := p.2.1.getD (fd p.1 + p.2.2) []
      let shifted := (List.range p.2.2).map (fun _ => ([] : List E)) ++
        (fQ p.1).map (pMul (fP p.1) c)
      bSub (fP p.1) p.2.1 shifted := by
  have haP := hfP.comp (Computable.fst (α := α) (β := List (List E) × ℕ))
  have haQ := hfQ.comp (Computable.fst (α := α) (β := List (List E) × ℕ))
  have had := hfd.comp (Computable.fst (α := α) (β := List (List E) × ℕ))
  have hr := Computable.fst.comp (Computable.snd (α := α) (β := List (List E) × ℕ))
  have hs := Computable.snd.comp (Computable.snd (α := α) (β := List (List E) × ℕ))
  have hc := (Primrec.list_getD ([] : List E)).to_comp.comp hr (Primrec.nat_add.to_comp.comp had hs)
  have hzeros := computable_list_map (Primrec.list_range.to_comp.comp hs)
    (Computable.const ([] : List E)).to₂
  have hmapQ := computable_list_map haQ
    (hpMul.comp (Computable.pair (haP.comp Computable.fst)
      (Computable.pair (hc.comp Computable.fst) Computable.snd))).to₂
  exact hbSub.comp (Computable.pair haP
    (Computable.pair hr (Primrec.list_append.to_comp.comp hzeros hmapQ)))

private theorem comp_rawBivarModAux_aux {E : Type} [Primcodable E]
    (mStep : E → List (List E) → ℕ → List (List E) → ℕ → List (List E))
    (hmStep : Computable fun p : (E × List (List E) × ℕ) × (List (List E) × ℕ) =>
      mStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) :
    Computable fun t : (E × List (List E) × ℕ) × ℕ × List (List E) =>
      (List.range t.2.1).reverse.foldl (mStep t.1.1 t.1.2.1 t.1.2.2) t.2.2 :=
  computable_list_foldl
    (Primrec.list_reverse.to_comp.comp
      (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.snd)))
    (Computable.snd.comp Computable.snd)
    (hmStep.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂

private theorem comp_rawBivarIsMonicOfDeg_aux {E : Type} [Primcodable E]
    (oneP : List E)
    (pEqb : E → List E → List E → Bool)
    (hpEqb : Computable fun t : E × List E × List E => pEqb t.1 t.2.1 t.2.2)
    (pIsZ : E → List E → Bool) (hpIsZ : Computable₂ pIsZ) :
    Computable fun t : E × List (List E) × ℕ =>
      pEqb t.1 (t.2.1.getD t.2.2 []) oneP &&
        (List.range t.2.1.length).all fun j =>
          if j ≤ t.2.2 then true else pIsZ t.1 (t.2.1.getD j []) := by
  have h1 : Computable fun t : E × List (List E) × ℕ => pEqb t.1 (t.2.1.getD t.2.2 []) oneP :=
    hpEqb.comp (Computable.pair Computable.fst
      (Computable.pair
        ((Primrec.list_getD ([] : List E)).to_comp.comp
          (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
        (Computable.const oneP)))
  have hpred : Computable₂ fun (t : E × List (List E) × ℕ) (j : ℕ) =>
      cond (decide (j ≤ t.2.2)) true (pIsZ t.1 (t.2.1.getD j [])) :=
    Computable.cond
      (Primrec.nat_le.decide.to_comp.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (Computable.const true)
      (hpIsZ.comp (Computable.fst.comp Computable.fst)
        ((Primrec.list_getD ([] : List E)).to_comp.comp
          (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd))
  have h2 : Computable fun t : E × List (List E) × ℕ =>
      (List.range t.2.1.length).all fun j =>
        if j ≤ t.2.2 then true else pIsZ t.1 (t.2.1.getD j []) :=
    (computable_list_all
      (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))) hpred).of_eq
      fun t => by congr 1; funext j; simp [Bool.cond_eq_ite]
  exact Primrec.and.to_comp.comp h1 h2

private theorem comp_rawBivarSubLists_gen {α E : Type} [Primcodable α] [Primcodable E]
    (fP : α → E) (fB : α → ℕ) (fr : α → List (List E)) (fd : α → ℕ)
    (hfP : Computable fP) (hfB : Computable fB) (hfr : Computable fr) (hfd : Computable fd)
    (pProdLin : E → List E → List E) (hpProdLin : Computable₂ pProdLin) :
    Computable fun a : α =>
      (List.range (fB a + 1)).map fun k =>
        ((listSublists ((fr a).getD k [])).filter fun sub => sub.length == fd a).map
          (pProdLin (fP a)) := by
  have hfilt : Computable₂ fun (a : α) (k : ℕ) =>
      (listSublists ((fr a).getD k [])).filter fun sub => sub.length == fd a :=
    computable_list_filter
      (comp_listSublists.comp
        ((Primrec.list_getD ([] : List E)).to_comp.comp (hfr.comp Computable.fst) Computable.snd))
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp Computable.snd)
        (hfd.comp (Computable.fst.comp Computable.fst))).to₂
  have hmap : Computable₂ fun (a : α) (k : ℕ) =>
      ((listSublists ((fr a).getD k [])).filter fun sub => sub.length == fd a).map
        (pProdLin (fP a)) :=
    computable_list_map hfilt
      (hpProdLin.comp (hfP.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂
  exact computable_list_map
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hfB)) hmap

private theorem comp_rawAbsIrredCheckDeg_gen {α E : Type} [Primcodable α] [Primcodable E]
    (fP : α → E) (fψ : α → List (List E)) (fr : α → List (List E)) (fd : α → ℕ)
    (hfP : Computable fP) (hfψ : Computable fψ) (hfr : Computable fr) (hfd : Computable fd)
    (bDeg : List (List E) → ℕ) (hbDeg : Computable bDeg)
    (bSubL : E → ℕ → List (List E) → ℕ → List (List (List E)))
    (hbSubL : Computable fun t : (E × ℕ × List (List E)) × ℕ => bSubL t.1.1 t.1.2.1 t.1.2.2 t.2)
    (bInterp : E → ℕ → ℕ → List (List E) → List (List E))
    (hbInterp : Computable fun t : E × ℕ × ℕ × List (List E) => bInterp t.1 t.2.1 t.2.2.1 t.2.2.2)
    (bIsZ : E → List (List E) → Bool) (hbIsZ : Computable₂ bIsZ)
    (bMod : E → List (List E) → List (List E) → ℕ → List (List E))
    (hbMod : Computable fun t : E × List (List E) × List (List E) × ℕ =>
      bMod t.1 t.2.1 t.2.2.1 t.2.2.2) :
    Computable fun a : α =>
      (listCartesianProd (bSubL (fP a) (bDeg (fψ a)) (fr a) (fd a))).all fun chosen =>
        !(bIsZ (fP a)
          (bMod (fP a) (fψ a) (bInterp (fP a) (bDeg (fψ a)) (fd a) chosen) (fd a))) := by
  have hB := hbDeg.comp hfψ
  have hcart := comp_listCartesianProd.comp
    (hbSubL.comp (Computable.pair (Computable.pair hfP (Computable.pair hB hfr)) hfd))
  have haP := hfP.comp (Computable.fst (α := α) (β := List (List E)))
  have haψ := hfψ.comp (Computable.fst (α := α) (β := List (List E)))
  have had := hfd.comp (Computable.fst (α := α) (β := List (List E)))
  have haB := hB.comp (Computable.fst (α := α) (β := List (List E)))
  have hch := Computable.snd (α := α) (β := List (List E))
  have hQ := hbInterp.comp (Computable.pair haP (Computable.pair haB (Computable.pair had hch)))
  have hchk : Computable₂ fun (a : α) (chosen : List (List E)) =>
      !(bIsZ (fP a) (bMod (fP a) (fψ a)
        (bInterp (fP a) (bDeg (fψ a)) (fd a) chosen) (fd a))) :=
    Primrec.not.to_comp.comp
      (hbIsZ.comp haP (hbMod.comp (Computable.pair haP (Computable.pair haψ
        (Computable.pair hQ had)))))
  exact computable_list_all hcart hchk

private theorem comp_rawAbsIrredCheck_gen {α E : Type} [Primcodable α] [Primcodable E]
    (fP : α → E) (fψ : α → List (List E)) (fs : α → ℕ) (fr : α → List (List E))
    (hfP : Computable fP) (hfψ : Computable fψ) (hfs : Computable fs) (hfr : Computable fr)
    (bDeg : List (List E) → ℕ) (hbDeg : Computable bDeg)
    (bMonic : E → List (List E) → ℕ → Bool)
    (hbMonic : Computable fun t : E × List (List E) × ℕ => bMonic t.1 t.2.1 t.2.2)
    (pEqb : E → List E → List E → Bool)
    (hpEqb : Computable fun t : E × List E × List E => pEqb t.1 t.2.1 t.2.2)
    (bEval : E → List (List E) → ℕ → List E)
    (hbEval : Computable fun t : E × List (List E) × ℕ => bEval t.1 t.2.1 t.2.2)
    (pProdLin : E → List E → List E) (hpProdLin : Computable₂ pProdLin)
    (chkDeg : E → List (List E) → List (List E) → ℕ → Bool)
    (hchkDeg : Computable fun t : (E × List (List E) × List (List E)) × ℕ =>
      chkDeg t.1.1 t.1.2.1 t.1.2.2 t.2) :
    Computable fun a : α =>
      let B := bDeg (fψ a)
      decide (2 ≤ fs a) &&
      bMonic (fP a) (fψ a) (fs a) &&
      ((fr a).length == B + 1) &&
      (List.range (B + 1)).all (fun k =>
        pEqb (fP a) (bEval (fP a) (fψ a) k) (pProdLin (fP a) ((fr a).getD k []))) &&
      ((List.range (fs a / 2)).map (· + 1)).all (chkDeg (fP a) (fψ a) (fr a)) := by
  have hB := hbDeg.comp hfψ
  have hc1 := Primrec.nat_le.decide.to_comp.comp (Computable.const 2) hfs
  have hc2 := hbMonic.comp (Computable.pair hfP (Computable.pair hfψ hfs))
  have hc3 := Primrec.beq.to_comp.comp
    (Primrec.list_length.to_comp.comp hfr) (Primrec.succ.to_comp.comp hB)
  have hc4 := computable_list_all
    (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp hB))
    (hpEqb.comp (Computable.pair (hfP.comp Computable.fst)
      (Computable.pair
        (hbEval.comp (Computable.pair (hfP.comp Computable.fst)
          (Computable.pair (hfψ.comp Computable.fst) Computable.snd)))
        (hpProdLin.comp (hfP.comp Computable.fst)
          ((Primrec.list_getD ([] : List E)).to_comp.comp
            (hfr.comp Computable.fst) Computable.snd))))).to₂
  have hds := computable_list_map
    (Primrec.list_range.to_comp.comp (Primrec.nat_div.to_comp.comp hfs (Computable.const 2)))
    (Primrec.succ.to_comp.comp Computable.snd).to₂
  have hc5 := computable_list_all hds
    (hchkDeg.comp (Computable.pair
      (Computable.pair (hfP.comp Computable.fst)
        (Computable.pair (hfψ.comp Computable.fst) (hfr.comp Computable.fst)))
      Computable.snd)).to₂
  exact Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hc1 hc2) hc3) hc4) hc5

theorem comp_rawAbsIrredCheck :
    @Computable (RawAlgElem × RawAlgBivar × ℕ × List (List RawAlgElem)) Bool
      (@Primcodable.prod _ _ (@Primcodable.list _ effectiveRat.prim)
        (@Primcodable.prod _ _
          (@Primcodable.list _ (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim)))
          (@Primcodable.prod _ _ _
            (@Primcodable.list _ (@Primcodable.list _ (@Primcodable.list _ effectiveRat.prim))))))
      _ (fun t => rawAbsIrredCheck t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  let _ : Primcodable effectiveRat.Code := effectiveRat.prim
  have hbSub : Computable fun t : RawAlgElem × RawAlgBivar × RawAlgBivar =>
      rawBivarSub t.1 t.2.1 t.2.2 :=
    @comp_rawBivarSub_aux RawAlgElem _ rawPolySub comp_rawPolySub
  have hbIsZ : Computable₂ rawBivarIsZero :=
    @comp_rawBivarIsZero_aux RawAlgElem _ rawPolyIsZero comp_rawPolyIsZero
  have hbEval : Computable fun t : RawAlgElem × RawAlgBivar × ℕ =>
      rawBivarEvalNat t.1 t.2.1 t.2.2 :=
    @comp_rawBivarEvalNat_aux RawAlgElem _ rawPolyEvalNat comp_rawPolyEvalNat
  have hbDeg : Computable rawBivarDegBound := @comp_rawBivarDegBound_aux RawAlgElem _
  have hiCoeff : Computable fun s : (RawAlgElem × ℕ × List RawAlgPoly) × ℕ =>
      rawBivarInterpCoeff s.1.1 s.1.2.1 s.1.2.2 s.2 :=
    @comp_rawBivarInterpCoeff_gen ((RawAlgElem × ℕ × List RawAlgPoly) × ℕ)
      effectiveRat.Code RawAlgElem _ _ _ rawAlgZero
      (fun s => s.1.1) (fun s => s.1.2.1) (fun s => s.1.2.2) (fun s => s.2)
      (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      Computable.snd
      (lagrangeBasis effectiveRat) (comp_lagrangeBasis effectiveRat)
      rawAlgScaleRat comp_rawAlgScaleRat rawPolyAdd comp_rawPolyAdd
  have hbInterp : Computable fun t : RawAlgElem × ℕ × ℕ × List RawAlgPoly =>
      rawBivarInterp t.1 t.2.1 t.2.2.1 t.2.2.2 :=
    @comp_rawBivarInterp_aux RawAlgElem _ rawBivarInterpCoeff hiCoeff
  have hmStep : Computable fun p : (RawAlgElem × RawAlgBivar × ℕ) × (RawAlgBivar × ℕ) =>
      rawBivarModStep p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 :=
    @comp_rawBivarModStep_gen (RawAlgElem × RawAlgBivar × ℕ) RawAlgElem _ _
      (fun a => a.1) (fun a => a.2.1) (fun a => a.2.2)
      Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
      rawPolyMul comp_rawPolyMul rawBivarSub hbSub
  have hbModAux : Computable fun t : (RawAlgElem × RawAlgBivar × ℕ) × ℕ × RawAlgBivar =>
      rawBivarModAux t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 :=
    @comp_rawBivarModAux_aux RawAlgElem _ rawBivarModStep hmStep
  have hbMod : Computable fun t : RawAlgElem × RawAlgBivar × RawAlgBivar × ℕ =>
      rawBivarModByMonic t.1 t.2.1 t.2.2.1 t.2.2.2 :=
    hbModAux.comp (Computable.pair
      (Computable.pair Computable.fst
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.snd))
          (Computable.snd.comp (Computable.snd.comp Computable.snd))))
      (Computable.pair
        (Primrec.nat_sub.to_comp.comp
          (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp (Computable.snd.comp Computable.snd)))
        (Computable.fst.comp Computable.snd)))
  have hbMonic : Computable fun t : RawAlgElem × RawAlgBivar × ℕ =>
      rawBivarIsMonicOfDeg t.1 t.2.1 t.2.2 :=
    @comp_rawBivarIsMonicOfDeg_aux RawAlgElem _ rawPolyOne
      rawPolyEqb comp_rawPolyEqb rawPolyIsZero comp_rawPolyIsZero
  have hbSubL : Computable fun t : (RawAlgElem × ℕ × List (List RawAlgElem)) × ℕ =>
      rawBivarSubLists t.1.1 t.1.2.1 t.1.2.2 t.2 :=
    @comp_rawBivarSubLists_gen ((RawAlgElem × ℕ × List (List RawAlgElem)) × ℕ) RawAlgElem _ _
      (fun t => t.1.1) (fun t => t.1.2.1) (fun t => t.1.2.2) (fun t => t.2)
      (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      Computable.snd
      rawPolyProdLinear comp_rawPolyProdLinear
  have hchkDeg : Computable fun t : (RawAlgElem × RawAlgBivar × List (List RawAlgElem)) × ℕ =>
      rawAbsIrredCheckDeg t.1.1 t.1.2.1 t.1.2.2 t.2 :=
    @comp_rawAbsIrredCheckDeg_gen ((RawAlgElem × RawAlgBivar × List (List RawAlgElem)) × ℕ)
      RawAlgElem _ _
      (fun t => t.1.1) (fun t => t.1.2.1) (fun t => t.1.2.2) (fun t => t.2)
      (Computable.fst.comp Computable.fst)
      (Computable.fst.comp (Computable.snd.comp Computable.fst))
      (Computable.snd.comp (Computable.snd.comp Computable.fst))
      Computable.snd
      rawBivarDegBound hbDeg rawBivarSubLists hbSubL rawBivarInterp hbInterp
      rawBivarIsZero hbIsZ rawBivarModByMonic hbMod
  exact @comp_rawAbsIrredCheck_gen (RawAlgElem × RawAlgBivar × ℕ × List (List RawAlgElem))
    RawAlgElem _ _
    (fun t => t.1) (fun t => t.2.1) (fun t => t.2.2.1) (fun t => t.2.2.2)
    Computable.fst (Computable.fst.comp Computable.snd)
    (Computable.fst.comp (Computable.snd.comp Computable.snd))
    (Computable.snd.comp (Computable.snd.comp Computable.snd))
    rawBivarDegBound hbDeg rawBivarIsMonicOfDeg hbMonic rawPolyEqb comp_rawPolyEqb
    rawBivarEvalNat hbEval rawPolyProdLinear comp_rawPolyProdLinear
    rawAbsIrredCheckDeg hchkDeg

end EffectiveQBarCertificate

end

end Papers.arxiv_2607_02751
