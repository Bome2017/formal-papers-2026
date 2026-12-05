module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, "On systematicity of linear
   function-correcting codes", arXiv:2608.29389 (v1), https://arxiv.org/abs/2608.29389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned

import Mathlib.Data.ENat.Lattice
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Encodings, Function-Separation Distance, and UEP Parameters

Core definitions and foundational properties for function-correcting codes (FCCs),
function-separation distance, and unequal error protection (UEP) parameters over finite fields.

## Main declarations

* `Papers.arxiv_2608_29389.IsEncoding`: injectivity predicate for an encoding `V → (Fin n → F)`.
* `Papers.arxiv_2608_29389.genMatrix`: generator matrix `G_B(Enc)` of a linear encoding
  relative to a basis `B`.
* `Papers.arxiv_2608_29389.IsSystematic`: systematicity relative to a distinguished basis `E`.
* `Papers.arxiv_2608_29389.funcSepDist`: function-separation distance `δ_Enc(f)` in `ℕ∞`.
* `Papers.arxiv_2608_29389.IsFunctionCorrectingCode` and `optFCCRedundancy`: `(f, t)`-FCCs and
  optimal systematic redundancy `r_f(k, t)`.
* `Papers.arxiv_2608_29389.optFreeLinRedundancy` and `optSysLinRedundancy`: optimal free and
  systematic linear redundancies `r_f^{free,lin}(d)` and `r_{f,E}^{sys,lin}(d)`.
* `Papers.arxiv_2608_29389.exists_decoder_iff_le_funcSepDist`: error-recovery criterion
  `δ_Enc(f) ≥ 2t + 1`.
* `Papers.arxiv_2608_29389.funcSepDist_eq_of_fiber_iff` and `funcSepDist_eq_of_ker_eq`:
  fiber and kernel invariance of function-separation distance.
* `Papers.arxiv_2608_29389.outputSep`, `inputSep`, `matrixInputSep`, `compProj`, `compSep`:
  output-coordinate, input-coordinate, matrix, and component UEP separation parameters.

## Source correspondence

* `def:encodings` (`systematicity.tex:281-320`): `IsEncoding`, `genMatrix`, `IsSystematic`
* `def:fcc` (`systematicity.tex:323-335`): `IsFunctionCorrectingCode`
* `def:optimal-redundancy` (`systematicity.tex:338-343`): `optFCCRedundancy`
* `def:function-separation` (`systematicity.tex:351-368`): `funcSepDist`
* `prop:separation-criterion` (`systematicity.tex:371-388`): `exists_decoder_iff_le_funcSepDist`
* `prop:fiber-invariance` (`systematicity.tex:394-402`): `funcSepDist_eq_of_fiber_iff`
* `cor:kernel-invariance` (`systematicity.tex:405-409`): `funcSepDist_eq_of_ker_eq`
* `def:output-separation` (`systematicity.tex:414-421`): `outputSep`
* `def:input-separation` (`systematicity.tex:424-441`): `inputSep`, `sepVector`, `matrixInputSep`
* `def:component-separation` (`systematicity.tex:446-468`): `compProj`, `compSep`, `compSepVector`
* `def:free-systematic-redundancy` (`systematicity.tex:761-785`): `optFreeLinRedundancy`,
  `optSysLinRedundancy`
-/

namespace Papers.arxiv_2608_29389

open scoped Matrix

@[expose] public section

section BasicEncodings

/-- An encoding of length `n` is an injective map `Enc : V → (Fin n → F)`, i.e., a bijection
onto its image code `Set.range Enc`. -/
def IsEncoding {F V : Type*} {n : ℕ} (Enc : V → (Fin n → F)) : Prop :=
  Function.Injective Enc

/-- Unfolding lemma for `IsEncoding`. -/
theorem isEncoding_def {F V : Type*} {n : ℕ} (Enc : V → (Fin n → F)) :
    IsEncoding Enc = Function.Injective Enc := rfl

/-- Characterization of `IsEncoding` as injectivity. -/
@[simp]
theorem isEncoding_iff {F V : Type*} {n : ℕ} (Enc : V → (Fin n → F)) :
    IsEncoding Enc ↔ Function.Injective Enc := Iff.rfl

/-- Cardinality of the image code of an encoding equals `Nat.card V`. -/
theorem natCard_range_of_isEncoding {F V : Type*} {n : ℕ}
    {Enc : V → (Fin n → F)} (hEnc : IsEncoding Enc) :
    Nat.card (Set.range Enc) = Nat.card V :=
  Nat.card_range_of_injective hEnc

end BasicEncodings

section LinearEncodings

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Any linear encoding has length `n ≥ finrank F V`. -/
theorem finrank_le_of_linear_isEncoding {n : ℕ}
    {Enc : V →ₗ[F] (Fin n → F)} (hEnc : IsEncoding Enc) :
    Module.finrank F V ≤ n := by
  have h1 : Module.finrank F V = Module.finrank F (LinearMap.range Enc) :=
    (LinearEquiv.ofInjective Enc hEnc).finrank_eq
  rw [h1]
  exact le_trans (Submodule.finrank_le _) (by simp)

/-- The generator matrix `G_B(Enc)` of a linear map `Enc : V →ₗ[F] (Fin n → F)` relative to a
basis `B` of `V`, whose `i`-th row is `Enc (B i)`. -/
noncomputable def genMatrix {k n : ℕ} (B : Module.Basis (Fin k) F V) (Enc : V →ₗ[F] (Fin n → F)) :
    Matrix (Fin k) (Fin n) F :=
  Matrix.of fun i j ↦ Enc (B i) j

/-- Unfolding lemma for `genMatrix`. -/
theorem genMatrix_def {k n : ℕ} (B : Module.Basis (Fin k) F V) (Enc : V →ₗ[F] (Fin n → F)) :
    genMatrix B Enc = Matrix.of fun i j ↦ Enc (B i) j := rfl

/-- Entrywise evaluation of `genMatrix`. -/
@[simp]
theorem genMatrix_apply {k n : ℕ} (B : Module.Basis (Fin k) F V) (Enc : V →ₗ[F] (Fin n → F))
    (i : Fin k) (j : Fin n) :
    genMatrix B Enc i j = Enc (B i) j := rfl

/-- Row evaluation of `genMatrix`. -/
@[simp]
theorem genMatrix_row {k n : ℕ} (B : Module.Basis (Fin k) F V) (Enc : V →ₗ[F] (Fin n → F))
    (i : Fin k) :
    (genMatrix B Enc).row i = Enc (B i) := by
  ext j
  rfl

/-- Evaluating a linear map `Enc` via coordinate row vector multiplication `B.equivFun v ᵥ* G`. -/
theorem equivFun_vecMul_genMatrix {k n : ℕ} (B : Module.Basis (Fin k) F V)
    (Enc : V →ₗ[F] (Fin n → F)) (v : V) :
    B.equivFun v ᵥ* genMatrix B Enc = Enc v := by
  ext j
  simp only [Matrix.vecMul, dotProduct, genMatrix_apply]
  have hv : v = ∑ i : Fin k, B.equivFun v i • B i := by
    simp [Module.Basis.equivFun_apply]
  conv_rhs => rw [hv, map_sum]
  simp [smul_eq_mul]

/-- The image code of a linear encoding has `genMatrix B Enc` as a generator matrix. -/
theorem isGeneratorMatrix_range_genMatrix {k n : ℕ} (B : Module.Basis (Fin k) F V)
    (Enc : V →ₗ[F] (Fin n → F)) :
    TauCeti.LinearCode.IsGeneratorMatrix (LinearMap.range Enc) (genMatrix B Enc) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨B.equivFun v, equivFun_vecMul_genMatrix B Enc v⟩
  · intro a
    refine ⟨∑ i : Fin k, a i • B i, ?_⟩
    rw [← equivFun_vecMul_genMatrix B Enc, ← B.equivFun_symm_apply, LinearEquiv.apply_symm_apply]

/-- The rows of `genMatrix B Enc` are linearly independent when `Enc` is injective. -/
theorem linearIndependent_row_genMatrix {k n : ℕ} (B : Module.Basis (Fin k) F V)
    {Enc : V →ₗ[F] (Fin n → F)} (hEnc : IsEncoding Enc) :
    LinearIndependent F (genMatrix B Enc).row := by
  have hrow : (genMatrix B Enc).row = fun i ↦ Enc (B i) := by
    ext i j
    rfl
  rw [hrow]
  exact B.linearIndependent.map' Enc (LinearMap.ker_eq_bot.mpr hEnc)

/-- A map `Enc : V → (Fin (k + r) → F)` is systematic relative to basis `E` if its first `k`
output coordinates equal `E.equivFun v` for every `v : V`. -/
def IsSystematic {k r : ℕ} (E : Module.Basis (Fin k) F V)
    (Enc : V → (Fin (k + r) → F)) : Prop :=
  ∃ p : V → (Fin r → F), ∀ v : V, Enc v = Fin.append (E.equivFun v) (p v)

/-- Unfolding lemma for `IsSystematic`. -/
theorem isSystematic_def {k r : ℕ} (E : Module.Basis (Fin k) F V)
    (Enc : V → (Fin (k + r) → F)) :
    IsSystematic E Enc =
      ∃ p : V → (Fin r → F), ∀ v : V, Enc v = Fin.append (E.equivFun v) (p v) := rfl

/-- Any systematic map is automatically an encoding (injective). -/
theorem IsSystematic.isEncoding {k r : ℕ} {E : Module.Basis (Fin k) F V}
    {Enc : V → (Fin (k + r) → F)} (hSys : IsSystematic E Enc) :
    IsEncoding Enc := by
  rcases hSys with ⟨p, hp⟩
  intro u v huv
  have h1 : E.equivFun u = E.equivFun v := by
    ext i
    have hi := congr_fun huv (Fin.castAdd r i)
    rw [hp u, hp v] at hi
    simpa [Fin.append_left] using hi
  exact E.equivFun.injective h1

/-- A linear map `Enc : V →ₗ[F] (Fin (k + r) → F)` is systematic relative to `E` if and only if
its generator matrix has the form `[I_k | P]` for some `P : Matrix (Fin k) (Fin r) F`. -/
theorem isSystematic_linear_iff_exists_parityMatrix {k r : ℕ}
    (E : Module.Basis (Fin k) F V) (Enc : V →ₗ[F] (Fin (k + r) → F)) :
    IsSystematic E Enc ↔
      ∃ P : Matrix (Fin k) (Fin r) F,
        genMatrix E Enc =
          (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) P).submatrix id finSumFinEquiv.symm := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨Matrix.of fun i j ↦ p (E i) j, ?_⟩
    ext i idx
    refine Fin.addCases ?_ ?_ idx
    · intro j
      simp [genMatrix_apply, hp (E i), Fin.append_left, Matrix.one_apply, Finsupp.single_apply]
    · intro j
      simp [genMatrix_apply, hp (E i), Fin.append_right]
  · rintro ⟨P, hP⟩
    refine ⟨fun v ↦ E.equivFun v ᵥ* P, fun v ↦ ?_⟩
    rw [← equivFun_vecMul_genMatrix E Enc v, hP]
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro j
      simp [Fin.append_left, Matrix.vecMul, dotProduct, Matrix.one_apply]
    · intro j
      simp [Fin.append_right, Matrix.vecMul, dotProduct]

end LinearEncodings

section FunctionSeparation

/-- The function-separation distance `δ_Enc(f)` in `ℕ∞` (with `min ∅ = ⊤`), defined as the
minimum Hamming distance `hammingDist (Enc u) (Enc v)` over all `u, v : V` with `f u ≠ f v`. -/
noncomputable def funcSepDist {F V α : Type*} [DecidableEq F] {n : ℕ}
    (Enc : V → (Fin n → F)) (f : V → α) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ u v : V, f u ≠ f v ∧ (hammingDist (Enc u) (Enc v) : ℕ∞) = d }

/-- Unfolding lemma for `funcSepDist`. -/
theorem funcSepDist_def {F V α : Type*} [DecidableEq F] {n : ℕ}
    (Enc : V → (Fin n → F)) (f : V → α) :
    funcSepDist Enc f =
      sInf { d : ℕ∞ | ∃ u v : V, f u ≠ f v ∧ (hammingDist (Enc u) (Enc v) : ℕ∞) = d } := rfl

/-- Characterization of `(d : ℕ∞) ≤ funcSepDist Enc f`. -/
theorem le_funcSepDist_iff {F V α : Type*} [DecidableEq F] {n : ℕ}
    (Enc : V → (Fin n → F)) (f : V → α) (d : ℕ) :
    (d : ℕ∞) ≤ funcSepDist Enc f ↔ ∀ u v : V, f u ≠ f v → d ≤ hammingDist (Enc u) (Enc v) := by
  simp only [funcSepDist_def, le_sInf_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro h u v huv
    exact Nat.cast_le.mp (h _ u v huv rfl)
  · rintro h _ u v huv rfl
    exact Nat.cast_le.mpr (h u v huv)

/-- Upper bound on `funcSepDist Enc f` from any pair with distinct function values. -/
theorem funcSepDist_le_of_ne {F V α : Type*} [DecidableEq F] {n : ℕ}
    (Enc : V → (Fin n → F)) (f : V → α) {u v : V} (huv : f u ≠ f v) :
    funcSepDist Enc f ≤ hammingDist (Enc u) (Enc v) :=
  sInf_le ⟨u, v, huv, rfl⟩

/-- `funcSepDist Enc f = ⊤` if and only if `f` is constant on `V`. -/
theorem funcSepDist_eq_top_iff {F V α : Type*} [DecidableEq F] {n : ℕ}
    (Enc : V → (Fin n → F)) (f : V → α) :
    funcSepDist Enc f = ⊤ ↔ ∀ u v : V, f u = f v := by
  constructor
  · intro h u v
    by_contra huv
    have hle := funcSepDist_le_of_ne Enc f huv
    rw [h, top_le_iff] at hle
    exact ENat.natCast_ne_top _ hle
  · intro h
    rw [eq_top_iff, funcSepDist_def, le_sInf_iff]
    rintro _ ⟨u, v, huv, _⟩
    exact absurd (h u v) huv

private lemma exists_midpoint_hammingDist {F : Type*} [DecidableEq F] {n : ℕ}
    (x z : Fin n → F) (t : ℕ) (hxz : hammingDist x z ≤ 2 * t) :
    ∃ y : Fin n → F, hammingDist y x ≤ t ∧ hammingDist y z ≤ t := by
  classical
  let D : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i ≠ z i)
  have hD : D.card = hammingDist x z := by
    simp [D, hammingDist]
  have hmin : min t D.card ≤ D.card := min_le_right _ _
  obtain ⟨S, hSD, hScard⟩ := Finset.exists_subset_card_eq hmin
  refine ⟨fun i ↦ if i ∈ S then z i else x i, ?_, ?_⟩
  · have hsub : Finset.univ.filter (fun i ↦ (if i ∈ S then z i else x i) ≠ x i) ⊆ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiS
      simp [hiS] at hi
    calc
      hammingDist (fun i ↦ if i ∈ S then z i else x i) x
          = (Finset.univ.filter (fun i ↦ (if i ∈ S then z i else x i) ≠ x i)).card := by
              simp [hammingDist]
      _ ≤ S.card := Finset.card_le_card hsub
      _ = min t D.card := hScard
      _ ≤ t := min_le_left _ _
  · have hsub : Finset.univ.filter (fun i ↦ (if i ∈ S then z i else x i) ≠ z i) ⊆ D \ S := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hiS : i ∈ S
      · simp [hiS] at hi
      · simp only [hiS, ↓reduceIte] at hi
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hiS⟩
    have hcard_sdiff : (D \ S).card = D.card - S.card := Finset.card_sdiff_of_subset hSD
    calc
      hammingDist (fun i ↦ if i ∈ S then z i else x i) z
          = (Finset.univ.filter (fun i ↦ (if i ∈ S then z i else x i) ≠ z i)).card := by
              simp [hammingDist]
      _ ≤ (D \ S).card := Finset.card_le_card hsub
      _ = D.card - S.card := hcard_sdiff
      _ = D.card - min t D.card := by rw [hScard]
      _ ≤ t := by omega

/-- Proposition `prop:separation-criterion`: a decoder recovering `f(v)` from any received word
within Hamming distance `t` of `Enc(v)` exists if and only if `δ_Enc(f) ≥ 2t + 1`. -/
theorem exists_decoder_iff_le_funcSepDist {F V α : Type*} [DecidableEq F] [Nonempty α] {n : ℕ}
    {Enc : V → (Fin n → F)} (_hEnc : IsEncoding Enc) (f : V → α) (t : ℕ) :
    (∃ g : (Fin n → F) → α, ∀ v : V, ∀ y : Fin n → F,
      hammingDist y (Enc v) ≤ t → g y = f v) ↔
      ((2 * t + 1 : ℕ) : ℕ∞) ≤ funcSepDist Enc f := by
  classical
  rw [le_funcSepDist_iff]
  constructor
  · rintro ⟨g, hg⟩ u v huv
    by_contra hlt
    push Not at hlt
    obtain ⟨y, hyu, hyv⟩ := exists_midpoint_hammingDist (Enc u) (Enc v) t (by omega)
    exact huv ((hg u y hyu).symm.trans (hg v y hyv))
  · intro hsep
    obtain ⟨y₀⟩ := ‹Nonempty α›
    let g : (Fin n → F) → α := fun y ↦
      if h : ∃ u : V, hammingDist y (Enc u) ≤ t then f h.choose else y₀
    refine ⟨g, fun v y hyv ↦ ?_⟩
    have hex : ∃ u : V, hammingDist y (Enc u) ≤ t := ⟨v, hyv⟩
    have hgy : g y = f hex.choose := by
      simp only [g]
      split_ifs
      rfl
    rw [hgy]
    by_contra hne
    have hdist := hsep hex.choose v hne
    have htri : hammingDist (Enc hex.choose) (Enc v) ≤ 2 * t := by
      calc
        hammingDist (Enc hex.choose) (Enc v)
            ≤ hammingDist (Enc hex.choose) y + hammingDist y (Enc v) :=
              hammingDist_triangle _ _ _
        _ = hammingDist y (Enc hex.choose) + hammingDist y (Enc v) := by
              rw [hammingDist_comm]
        _ ≤ t + t := Nat.add_le_add hex.choose_spec hyv
        _ = 2 * t := by omega
    omega

/-- Lemma `prop:fiber-invariance`: if `f` and `g` have the same fibers (`f u = f v ↔ g u = g v`),
then `δ_Enc(f) = δ_Enc(g)` for every map `Enc`. -/
theorem funcSepDist_eq_of_fiber_iff {F V α β : Type*} [DecidableEq F] {n : ℕ}
    (Enc : V → (Fin n → F)) {f : V → α} {g : V → β}
    (hfg : ∀ u v : V, f u = f v ↔ g u = g v) :
    funcSepDist Enc f = funcSepDist Enc g := by
  simp only [funcSepDist_def, ne_eq, hfg]

/-- Corollary `cor:kernel-invariance`: linear functions with the same kernel have the same
function-separation distance under every map `Enc`. -/
theorem funcSepDist_eq_of_ker_eq {F V W₁ W₂ : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [AddCommGroup W₁] [Module F W₁]
    [AddCommGroup W₂] [Module F W₂] {n : ℕ} (Enc : V → (Fin n → F))
    {f : V →ₗ[F] W₁} {g : V →ₗ[F] W₂} (hker : LinearMap.ker f = LinearMap.ker g) :
    funcSepDist Enc f = funcSepDist Enc g := by
  apply funcSepDist_eq_of_fiber_iff
  intro u v
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker, LinearMap.mem_ker, map_sub,
    sub_eq_zero]

end FunctionSeparation

section Redundancies

variable {F : Type*} [Field F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- A systematic map `Enc : V → (Fin (k + r) → F)` relative to `E` is an `(f, t)`-FCC if
`f u ≠ f v → 2 * t + 1 ≤ hammingDist (Enc u) (Enc v)` for all `u, v : V`. -/
def IsFunctionCorrectingCode {k r : ℕ} {α : Type*} (E : Module.Basis (Fin k) F V)
    (f : V → α) (t : ℕ) (Enc : V → (Fin (k + r) → F)) : Prop :=
  IsSystematic E Enc ∧ ∀ u v : V, f u ≠ f v → 2 * t + 1 ≤ hammingDist (Enc u) (Enc v)

/-- Unfolding lemma for `IsFunctionCorrectingCode`. -/
theorem isFunctionCorrectingCode_def {k r : ℕ} {α : Type*} (E : Module.Basis (Fin k) F V)
    (f : V → α) (t : ℕ) (Enc : V → (Fin (k + r) → F)) :
    IsFunctionCorrectingCode E f t Enc =
      (IsSystematic E Enc ∧ ∀ u v : V, f u ≠ f v → 2 * t + 1 ≤ hammingDist (Enc u) (Enc v)) := rfl

/-- Characterization of `IsFunctionCorrectingCode` via `funcSepDist`. -/
@[simp]
theorem isFunctionCorrectingCode_iff {k r : ℕ} {α : Type*} (E : Module.Basis (Fin k) F V)
    (f : V → α) (t : ℕ) (Enc : V → (Fin (k + r) → F)) :
    IsFunctionCorrectingCode E f t Enc ↔
      IsSystematic E Enc ∧ ((2 * t + 1 : ℕ) : ℕ∞) ≤ funcSepDist Enc f := by
  rw [isFunctionCorrectingCode_def, le_funcSepDist_iff]

/-- Optimal redundancy `r_f(k, t)` of an `(f, t)`-function-correcting code. -/
noncomputable def optFCCRedundancy {k : ℕ} {α : Type*} (E : Module.Basis (Fin k) F V)
    (f : V → α) (t : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ Enc : V → (Fin (k + r) → F), IsFunctionCorrectingCode E f t Enc }

/-- Unfolding lemma for `optFCCRedundancy`. -/
theorem optFCCRedundancy_def {k : ℕ} {α : Type*} (E : Module.Basis (Fin k) F V)
    (f : V → α) (t : ℕ) :
    optFCCRedundancy E f t =
      sInf { r : ℕ | ∃ Enc : V → (Fin (k + r) → F), IsFunctionCorrectingCode E f t Enc } := rfl

/-- Upper bound on `optFCCRedundancy` from an explicit `(f, t)`-FCC. -/
theorem optFCCRedundancy_le_of_exists {k r : ℕ} {α : Type*} {E : Module.Basis (Fin k) F V}
    {f : V → α} {t : ℕ} {Enc : V → (Fin (k + r) → F)}
    (h : IsFunctionCorrectingCode E f t Enc) :
    optFCCRedundancy E f t ≤ r :=
  Nat.sInf_le ⟨Enc, h⟩

/-- Optimal free linear redundancy `r_f^{free,lin}(d)`. -/
noncomputable def optFreeLinRedundancy {k l : ℕ} (f : V →ₗ[F] (Fin l → F)) (d : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
    IsEncoding Enc ∧ (d : ℕ∞) ≤ funcSepDist Enc f }

/-- Unfolding lemma for `optFreeLinRedundancy`. -/
theorem optFreeLinRedundancy_def {k l : ℕ} (f : V →ₗ[F] (Fin l → F)) (d : ℕ) :
    optFreeLinRedundancy (k := k) f d =
      sInf { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
        IsEncoding Enc ∧ (d : ℕ∞) ≤ funcSepDist Enc f } := rfl

/-- Upper bound on `optFreeLinRedundancy` from an explicit linear encoding. -/
theorem optFreeLinRedundancy_le_of_exists {k l r : ℕ} {f : V →ₗ[F] (Fin l → F)} {d : ℕ}
    {Enc : V →ₗ[F] (Fin (k + r) → F)} (hEnc : IsEncoding Enc)
    (hsep : (d : ℕ∞) ≤ funcSepDist Enc f) :
    optFreeLinRedundancy (k := k) f d ≤ r :=
  Nat.sInf_le ⟨Enc, hEnc, hsep⟩

/-- Optimal systematic linear redundancy `r_{f,E}^{sys,lin}(d)` relative to basis `E`. -/
noncomputable def optSysLinRedundancy {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) (d : ℕ) : ℕ :=
  sInf { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
    IsEncoding Enc ∧ IsSystematic E Enc ∧ (d : ℕ∞) ≤ funcSepDist Enc f }

/-- Unfolding lemma for `optSysLinRedundancy`. -/
theorem optSysLinRedundancy_def {k l : ℕ} (E : Module.Basis (Fin k) F V)
    (f : V →ₗ[F] (Fin l → F)) (d : ℕ) :
    optSysLinRedundancy E f d =
      sInf { r : ℕ | ∃ Enc : V →ₗ[F] (Fin (k + r) → F),
        IsEncoding Enc ∧ IsSystematic E Enc ∧ (d : ℕ∞) ≤ funcSepDist Enc f } := rfl

/-- Upper bound on `optSysLinRedundancy` from an explicit systematic linear encoding. -/
theorem optSysLinRedundancy_le_of_exists {k l r : ℕ} {E : Module.Basis (Fin k) F V}
    {f : V →ₗ[F] (Fin l → F)} {d : ℕ} {Enc : V →ₗ[F] (Fin (k + r) → F)}
    (hEnc : IsEncoding Enc) (hSys : IsSystematic E Enc)
    (hsep : (d : ℕ∞) ≤ funcSepDist Enc f) :
    optSysLinRedundancy E f d ≤ r :=
  Nat.sInf_le ⟨Enc, hEnc, hSys, hsep⟩

end Redundancies

section UEPParameters

variable {F : Type*} [Field F] [DecidableEq F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The `i`-th output separation `a_i(C)` of a linear code `C : TauCeti.LinearCode F (Fin n)`. -/
noncomputable def outputSep {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) (i : Fin n) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ c ∈ C, c i ≠ 0 ∧ (hammingNorm c : ℕ∞) = d }

/-- Unfolding lemma for `outputSep`. -/
theorem outputSep_def {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) (i : Fin n) :
    outputSep C i = sInf { d : ℕ∞ | ∃ c ∈ C, c i ≠ 0 ∧ (hammingNorm c : ℕ∞) = d } := rfl

/-- Characterization of `(d : ℕ∞) ≤ outputSep C i`. -/
theorem le_outputSep_iff {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) (i : Fin n) (d : ℕ) :
    (d : ℕ∞) ≤ outputSep C i ↔ ∀ c ∈ C, c i ≠ 0 → d ≤ hammingNorm c := by
  simp only [outputSep_def, le_sInf_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro h c hc hci
    exact Nat.cast_le.mp (h _ c hc hci rfl)
  · rintro h _ c hc hci rfl
    exact Nat.cast_le.mpr (h c hc hci)

/-- Upper bound on `outputSep C i` from any codeword `c ∈ C` with `c i ≠ 0`. -/
theorem outputSep_le_of_mem {n : ℕ} {C : TauCeti.LinearCode F (Fin n)} {i : Fin n}
    {c : Fin n → F} (hc : c ∈ C) (hci : c i ≠ 0) :
    outputSep C i ≤ hammingNorm c :=
  sInf_le ⟨c, hc, hci, rfl⟩

/-- The `i`-th input separation `s_i^B(Enc)` of `Enc` relative to basis `B`. -/
noncomputable def inputSep {k n : ℕ} (Enc : V → (Fin n → F))
    (B : Module.Basis (Fin k) F V) (i : Fin k) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ u v : V, B.equivFun u i ≠ B.equivFun v i ∧
    (hammingDist (Enc u) (Enc v) : ℕ∞) = d }

/-- Unfolding lemma for `inputSep`. -/
theorem inputSep_def {k n : ℕ} (Enc : V → (Fin n → F))
    (B : Module.Basis (Fin k) F V) (i : Fin k) :
    inputSep Enc B i = sInf { d : ℕ∞ | ∃ u v : V, B.equivFun u i ≠ B.equivFun v i ∧
      (hammingDist (Enc u) (Enc v) : ℕ∞) = d } := rfl

/-- Characterization of `(d : ℕ∞) ≤ inputSep Enc B i`. -/
theorem le_inputSep_iff {k n : ℕ} (Enc : V → (Fin n → F))
    (B : Module.Basis (Fin k) F V) (i : Fin k) (d : ℕ) :
    (d : ℕ∞) ≤ inputSep Enc B i ↔
      ∀ u v : V, B.equivFun u i ≠ B.equivFun v i → d ≤ hammingDist (Enc u) (Enc v) := by
  simp only [inputSep_def, le_sInf_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro h u v huv
    exact Nat.cast_le.mp (h _ u v huv rfl)
  · rintro h _ u v huv rfl
    exact Nat.cast_le.mpr (h u v huv)

/-- Upper bound on `inputSep Enc B i` from a pair differing in the `i`-th `B`-coordinate. -/
theorem inputSep_le_of_ne {k n : ℕ} (Enc : V → (Fin n → F))
    (B : Module.Basis (Fin k) F V) {i : Fin k} {u v : V}
    (huv : B.equivFun u i ≠ B.equivFun v i) :
    inputSep Enc B i ≤ hammingDist (Enc u) (Enc v) :=
  sInf_le ⟨u, v, huv, rfl⟩

/-- The separation vector `s^B(Enc) = (s_1^B(Enc), ..., s_k^B(Enc))` relative to basis `B`. -/
noncomputable def sepVector {k n : ℕ} (Enc : V → (Fin n → F))
    (B : Module.Basis (Fin k) F V) : Fin k → ℕ∞ :=
  fun i ↦ inputSep Enc B i

/-- Entrywise evaluation of `sepVector`. -/
@[simp]
theorem sepVector_apply {k n : ℕ} (Enc : V → (Fin n → F))
    (B : Module.Basis (Fin k) F V) (i : Fin k) :
    sepVector Enc B i = inputSep Enc B i := rfl

/-- The `i`-th input separation `s_i(G)` of a matrix `G : Matrix (Fin k) (Fin n) F`. -/
noncomputable def matrixInputSep {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (i : Fin k) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ a : Fin k → F, a i ≠ 0 ∧ (hammingNorm (a ᵥ* G) : ℕ∞) = d }

/-- Unfolding lemma for `matrixInputSep`. -/
theorem matrixInputSep_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (i : Fin k) :
    matrixInputSep G i =
      sInf { d : ℕ∞ | ∃ a : Fin k → F, a i ≠ 0 ∧ (hammingNorm (a ᵥ* G) : ℕ∞) = d } := rfl

/-- Characterization of `(d : ℕ∞) ≤ matrixInputSep G i`. -/
theorem le_matrixInputSep_iff {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (i : Fin k) (d : ℕ) :
    (d : ℕ∞) ≤ matrixInputSep G i ↔ ∀ a : Fin k → F, a i ≠ 0 → d ≤ hammingNorm (a ᵥ* G) := by
  simp only [matrixInputSep_def, le_sInf_iff, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro h a hai
    exact Nat.cast_le.mp (h _ a hai rfl)
  · rintro h _ a hai rfl
    exact Nat.cast_le.mpr (h a hai)

/-- Upper bound on `matrixInputSep G i` from any vector `a` with `a i ≠ 0`. -/
theorem matrixInputSep_le_of_ne {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) {i : Fin k}
    {a : Fin k → F} (hai : a i ≠ 0) :
    matrixInputSep G i ≤ hammingNorm (a ᵥ* G) :=
  sInf_le ⟨a, hai, rfl⟩

/-- For a linear map `Enc`, `inputSep Enc B i` equals `matrixInputSep (genMatrix B Enc) i`. -/
theorem inputSep_eq_matrixInputSep {k n : ℕ} (Enc : V →ₗ[F] (Fin n → F))
    (B : Module.Basis (Fin k) F V) (i : Fin k) :
    inputSep Enc B i = matrixInputSep (genMatrix B Enc) i := by
  apply le_antisymm
  · rw [matrixInputSep_def, le_sInf_iff]
    rintro _ ⟨a, hai, rfl⟩
    have hle := inputSep_le_of_ne Enc B (u := B.equivFun.symm a) (v := 0)
      (by rw [LinearEquiv.apply_symm_apply, map_zero]; exact hai)
    rw [map_zero, hammingDist_zero_right, ← equivFun_vecMul_genMatrix B Enc,
      LinearEquiv.apply_symm_apply] at hle
    exact hle
  · rw [inputSep_def, le_sInf_iff]
    rintro _ ⟨u, v, huv, rfl⟩
    have hw : (B.equivFun (u - v)) i ≠ 0 := by
      rw [map_sub, Pi.sub_apply, sub_ne_zero]
      exact huv
    have hle := matrixInputSep_le_of_ne (genMatrix B Enc) hw
    rw [equivFun_vecMul_genMatrix B Enc, map_sub] at hle
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add]
    exact hle

end UEPParameters

section ComponentUEP

variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The `i`-th component projection `ρ_i : V →ₗ[F] Vdecomp i` associated to an internal direct
sum decomposition `V = ⨁ i, Vdecomp i`. -/
noncomputable def compProj {m : ℕ} {Vdecomp : Fin m → Submodule F V}
    (hV : DirectSum.IsInternal Vdecomp) (i : Fin m) : V →ₗ[F] Vdecomp i :=
  (DirectSum.component F (Fin m) (fun j ↦ Vdecomp j) i).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Vdecomp) hV).symm.toLinearMap

/-- Unfolding lemma for `compProj`. -/
theorem compProj_def {m : ℕ} {Vdecomp : Fin m → Submodule F V}
    (hV : DirectSum.IsInternal Vdecomp) (i : Fin m) :
    compProj hV i = (DirectSum.component F (Fin m) (fun j ↦ Vdecomp j) i).comp
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap Vdecomp) hV).symm.toLinearMap := rfl

/-- Evaluation of `compProj`. -/
@[simp]
theorem compProj_apply {m : ℕ} {Vdecomp : Fin m → Submodule F V}
    (hV : DirectSum.IsInternal Vdecomp) (i : Fin m) (v : V) :
    compProj hV i v =
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap Vdecomp) hV).symm v i := rfl

/-- The `i`-th component separation `s_i^V(Enc)` relative to an internal direct sum
decomposition `hV : DirectSum.IsInternal Vdecomp`. -/
noncomputable def compSep [DecidableEq F] {m n : ℕ} (Enc : V → (Fin n → F))
    {Vdecomp : Fin m → Submodule F V} (hV : DirectSum.IsInternal Vdecomp) (i : Fin m) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ u v : V, compProj hV i u ≠ compProj hV i v ∧
    (hammingDist (Enc u) (Enc v) : ℕ∞) = d }

/-- Unfolding lemma for `compSep`. -/
theorem compSep_def [DecidableEq F] {m n : ℕ} (Enc : V → (Fin n → F))
    {Vdecomp : Fin m → Submodule F V} (hV : DirectSum.IsInternal Vdecomp) (i : Fin m) :
    compSep Enc hV i = sInf { d : ℕ∞ | ∃ u v : V, compProj hV i u ≠ compProj hV i v ∧
      (hammingDist (Enc u) (Enc v) : ℕ∞) = d } := rfl

/-- The component separation vector `s^V(Enc) = (s_1^V(Enc), ..., s_m^V(Enc))`. -/
noncomputable def compSepVector [DecidableEq F] {m n : ℕ} (Enc : V → (Fin n → F))
    {Vdecomp : Fin m → Submodule F V} (hV : DirectSum.IsInternal Vdecomp) : Fin m → ℕ∞ :=
  fun i ↦ compSep Enc hV i

/-- Entrywise evaluation of `compSepVector`. -/
@[simp]
theorem compSepVector_apply [DecidableEq F] {m n : ℕ} (Enc : V → (Fin n → F))
    {Vdecomp : Fin m → Submodule F V} (hV : DirectSum.IsInternal Vdecomp) (i : Fin m) :
    compSepVector Enc hV i = compSep Enc hV i := rfl

end ComponentUEP

end

end Papers.arxiv_2608_29389
