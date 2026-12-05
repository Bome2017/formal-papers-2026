module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "On $q$-pre-Lie
   algebras", arXiv:2607.08389v3, https://arxiv.org/abs/2607.08389. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_08389/README.md.
-/

public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Geometry.Lie.ComplexProduct
public import Papers.arxiv_2607_08389.Constructions
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

import Mathlib.Tactic.LinearCombination

/-!
# $q$-Pre-Lie Algebras and $q$-Novikov Algebras (Section 2.3)

Formalization of `q-pre-Lie_algebras-11-13-Final-1.tex`
(`arXiv:2607.08389v3`), Section 2.3 (L827–1043), together with explicit sharpness witnesses for
the side conditions `p ≠ -1`, `p ^ 2 - p + 1 ≠ 0`, and `(2 : k) ≠ 0`. Main results: `IsQNovikov`
(`q ≠ 0`), `LeftNovikovRing`/`LeftNovikovAlgebra` bridges, `pAlgebraMul` (`\ref{qprenov1}`,
`\ref{qprenov2}`), `fgMul` (Example L938–944), `balinskiiNovikovBracket` (`\ref{pro-corr}`),
`pLaurentBracket` (`\ref{construct1}`), `IsAdmissiblePair` (`\ref{construct2}`),
`admissiblePairTensorBracket` (Prop L1018–1038), and sharpness witnesses
(`pLaurentNegOneCounterMul`, `quadRootCounterMul`, `admissiblePairTensorBracket_complex_sharpness`).
-/

public section

namespace Papers.arxiv_2607_08389

open LinearMap
open scoped TensorProduct

section QNovikovDefs
variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

/-- Definition of a $q$-Novikov algebra (`q ≠ 0`, L828–835). -/
def IsQNovikov (q : k) (mul : A →ₗ[k] A →ₗ[k] A) : Prop :=
  q ≠ 0 ∧
  (∀ a b c : A, q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
  (∀ a b c : A, (q - 1) • mul a (commBracket mul b c) = q • (mul (mul a b) c - mul (mul a c) b))
/-- Definitional unfolding of `IsQNovikov`. -/
theorem isQNovikov_def (q : k) (mul : A →ₗ[k] A →ₗ[k] A) : IsQNovikov q mul ↔
    q ≠ 0 ∧
    (∀ a b c : A, q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
    (∀ a b c : A, (q - 1) • mul a (commBracket mul b c) =
      q • (mul (mul a b) c - mul (mul a c) b)) := Iff.rfl
/-- Evaluation characterization of `IsQNovikov`. -/
@[simp] theorem isQNovikov_iff (q : k) (mul : A →ₗ[k] A →ₗ[k] A) : IsQNovikov q mul ↔
    q ≠ 0 ∧
    (∀ a b c : A, q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
    (∀ a b c : A, (q - 1) • mul a (commBracket mul b c) =
      q • (mul (mul a b) c - mul (mul a c) b)) := Iff.rfl
/-- Nonvanishing scalar condition `q ≠ 0` extracted from `IsQNovikov`. -/
theorem IsQNovikov.ne_zero {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQNovikov q mul) : q ≠ 0 :=
  h.1
/-- First $q$-Novikov identity extracted from `IsQNovikov`. -/
theorem IsQNovikov.eq_one {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQNovikov q mul) (a b c : A) :
    q • (mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c := h.2.1 a b c
/-- Second $q$-Novikov identity extracted from `IsQNovikov`. -/
theorem IsQNovikov.eq_two {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQNovikov q mul) (a b c : A) :
    (q - 1) • mul a (commBracket mul b c) = q • (mul (mul a b) c - mul (mul a c) b) := h.2.2 a b c
/-- No bilinear multiplication can be a $0$-Novikov algebra (`q ∈ k^\times`). -/
theorem not_isQNovikov_zero (mul : A →ₗ[k] A →ₗ[k] A) : ¬ IsQNovikov (0 : k) mul :=
  fun h ↦ h.ne_zero rfl
/-- Scaling a $q$-Novikov multiplication by any scalar preserves `IsQNovikov q`. -/
theorem IsQNovikov.smul {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQNovikov q mul) (c : k) :
    IsQNovikov q (c • mul) := by
  have hbr : ∀ x y : A, commBracket (c • mul) x y = c • commBracket mul x y := fun x y ↦ by
    simp only [commBracket_apply, LinearMap.smul_apply]; module
  refine ⟨h.ne_zero, fun a b d ↦ ?_, fun a b d ↦ ?_⟩ <;> simp only [LinearMap.smul_apply, hbr,
    map_smul, smul_smul]
  · rw [← smul_sub, smul_comm q, congrArg ((c * c) • ·) (h.eq_one a b d)]
  · have h2 := congrArg ((c * c) • ·) (h.eq_two a b d)
    rw [mul_comm (q - 1), ← smul_smul, h2, smul_comm, smul_sub]
/-- Remark (Section 2.3): A $1$-Novikov algebra is left-symmetric with right-commuting product. -/
theorem isQNovikov_one_iff [Nontrivial k] (mul : A →ₗ[k] A →ₗ[k] A) : IsQNovikov (1 : k) mul ↔
    IsLeftSymmetric mul ∧ ∀ a b c : A, mul (mul a b) c = mul (mul a c) b := by
  rw [isQNovikov_iff, ← isQPreLie_one_iff_isLeftSymmetric, isQPreLie_iff]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨⟨one_ne_zero, h1, fun _ _ _ ↦ by rw [sub_self, zero_smul]⟩,
      fun a b c ↦ ?_⟩,
    fun ⟨⟨_, h1, _⟩, hrc⟩ ↦
      ⟨one_ne_zero, h1, fun a b c ↦ by rw [sub_self, zero_smul, one_smul, hrc a b c, sub_self]⟩⟩
  have h := h2 a b c; simp only [sub_self, zero_smul, one_smul] at h; exact sub_eq_zero.mp h.symm
/-- Left Novikov ring structure on `BilinAlg mul` induced by `IsQNovikov (1 : k) mul`. -/
@[instance_reducible]
def bilinAlgLeftNovikovRing [Nontrivial k] {mul : A →ₗ[k] A →ₗ[k] A}
    (h : IsQNovikov (1 : k) mul) : LeftNovikovRing (BilinAlg mul) where
  __ := BilinAlg.leftPreLieRing ((isQNovikov_one_iff mul).mp h).1
  mul_right_comm' _ _ _ := (ofBilinAlg mul).injective <| by
    simpa [ofBilinAlg_mul] using ((isQNovikov_one_iff mul).mp h).2 _ _ _
/-- Left Novikov `k`-algebra structure on `BilinAlg mul` induced by `IsQNovikov (1 : k) mul`. -/
@[instance_reducible]
def bilinAlgLeftNovikovAlgebra [Nontrivial k] {mul : A →ₗ[k] A →ₗ[k] A}
    (h : IsQNovikov (1 : k) mul) :
    @LeftNovikovAlgebra k (BilinAlg mul) _ (bilinAlgLeftNovikovRing h) :=
  let := bilinAlgLeftNovikovRing h
  { __ := BilinAlg.leftPreLieAlgebra ((isQNovikov_one_iff mul).mp h).1 }
/-- Any `LeftNovikovAlgebra k B` is a $1$-Novikov algebra. -/
theorem leftNovikovAlgebra_isQNovikov_one [Nontrivial k] {B : Type*} [LeftNovikovRing B]
    [LeftNovikovAlgebra k B] : IsQNovikov (1 : k) (LinearMap.mul k B) :=
  (isQNovikov_one_iff _).mpr
    ⟨LeftPreLieAlgebra.isLeftSymmetric_mul, fun a b c ↦ LeftNovikovRing.mul_right_comm a b c⟩
/-- Equivalence between `IsQNovikov (1 : k) mul` and a compatible `LeftNovikovRing` instance. -/
theorem isQNovikov_one_iff_leftNovikovRing [Nontrivial k] (mul : A →ₗ[k] A →ₗ[k] A) :
    IsQNovikov (1 : k) mul ↔
      ∃ inst : LeftNovikovRing (BilinAlg mul),
        inst.toLeftPreLieRing.toNonUnitalNonAssocRing = BilinAlg.instNonUnitalNonAssocRing := by
  refine ⟨fun h ↦ ⟨bilinAlgLeftNovikovRing h, rfl⟩, fun ⟨inst, hinst⟩ ↦ ?_⟩
  have htr : ∀ {P : NonUnitalNonAssocRing (BilinAlg mul) → Prop} {r₁ r₂},
      r₁ = r₂ → P r₁ → P r₂ := fun e h ↦ e ▸ h
  rw [isQNovikov_one_iff]; let x := toBilinAlg mul; refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simpa [x, associator_apply] using congrArg BilinAlg.val <| htr (P := fun r ↦
      @associator _ r (x a) (x b) (x c) = @associator _ r (x b) (x a) (x c)) hinst
      (@LeftPreLieRing.assoc_symm _ inst.toLeftPreLieRing _ _ _)
  · let m (r : NonUnitalNonAssocRing (BilinAlg mul)) := @HMul.hMul _ _ _ (@instHMul _ r.toMul)
    simpa [x, m] using congrArg BilinAlg.val <| htr (P := fun r ↦
      m r (m r (x a) (x b)) (x c) = m r (m r (x a) (x c)) (x b)) hinst
      (@LeftNovikovRing.mul_right_comm _ inst _ _ _)
/-- Remark (Sec 2.3): A `-1`-Novikov algebra is an admissible Novikov algebra (`\cite{LB}`). -/
theorem isQNovikov_neg_one_iff [Nontrivial k] (mul : A →ₗ[k] A →ₗ[k] A) :
    IsQNovikov (-1 : k) mul ↔
      (∀ a b c : A, -(mul a (mul b c) - mul b (mul a c)) = mul (commBracket mul a b) c) ∧
      (∀ a b c : A, (2 : k) • mul a (commBracket mul b c) = mul (mul a b) c - mul (mul a c) b) := by
  rw [isQNovikov_iff, and_iff_right (neg_ne_zero.mpr one_ne_zero)]
  exact and_congr (forall₃_congr fun _ _ _ ↦ by rw [neg_one_smul])
    (forall₃_congr fun _ _ _ ↦ by
      rw [show (-1 - 1 : k) = -(2 : k) by ring, neg_smul, neg_one_smul, neg_inj])

end QNovikovDefs

/-- Algebraic cyclic identity for any $q$-Novikov algebra over a commutative ring. -/
theorem isQNovikov_cyclic_mul_commBracket {k A : Type*} [CommRing k] [AddCommGroup A]
    [Module k A] {q : k} {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQNovikov q mul) (a b c : A) :
    (q ^ 2 - q + 1) • (mul (commBracket mul a b) c + mul (commBracket mul b c) a +
      mul (commBracket mul c a) b) = 0 := by
  let br := commBracket mul
  let S1 := mul a (br b c) + mul b (br c a) + mul c (br a b)
  let S2 := mul (br a b) c + mul (br b c) a + mul (br c a) b
  have hS1 : (q - 1) • S1 = q • S2 := by
    simp only [S1, br, smul_add, h.eq_two]; rw [← smul_add, ← smul_add]; congr 1
    simp only [S2, br, commBracket_apply, map_sub, LinearMap.sub_apply]; abel
  have hS2 : q • S1 = S2 := by
    rw [show q • S1 = q • (mul a (mul b c) - mul b (mul a c)) + q • (mul b (mul c a) -
      mul c (mul b a)) + q • (mul c (mul a b) - mul a (mul c b)) by
        simp only [S1, br, commBracket_apply, map_sub, smul_add, smul_sub]; abel,
      h.eq_one a b c, h.eq_one b c a, h.eq_one c a b]
  rw [show (q ^ 2 - q + 1) • S2 = q • (q • S2) - (q - 1) • S2 by module, ← hS1, ← hS2]; module
/-- Prop `\ref{qpretoqnov}`: If `q ^ 2 - q + 1 ≠ 0`, a $q$-Novikov algebra is $q$-pre-Lie. -/
theorem isQPreLie_of_isQNovikov {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    {q : k} (hq : q ^ 2 - q + 1 ≠ 0) {mul : A →ₗ[k] A →ₗ[k] A} (h : IsQNovikov q mul) :
    IsQPreLie q mul := by
  refine (isQPreLie_iff _ _).mpr ⟨h.ne_zero, h.eq_one, fun a b c ↦ ?_⟩
  rw [(smul_eq_zero.mp (isQNovikov_cyclic_mul_commBracket h a b c)).resolve_left hq, smul_zero]

section PAlgebraCommRing
variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

/-- Dzhumadil'daev's $p$-algebra product `a ∘ b := a * b + p • (b * a)`. -/
def pAlgebraMul (p : k) (mul : A →ₗ[k] A →ₗ[k] A) : A →ₗ[k] A →ₗ[k] A := mul + p • mul.flip
/-- Definitional unfolding of `pAlgebraMul`. -/
theorem pAlgebraMul_def (p : k) (mul : A →ₗ[k] A →ₗ[k] A) :
    pAlgebraMul p mul = mul + p • mul.flip := by unfold pAlgebraMul; rfl
/-- Evaluation formula for `pAlgebraMul`. -/
@[simp] theorem pAlgebraMul_apply (p : k) (mul : A →ₗ[k] A →ₗ[k] A) (a b : A) :
    pAlgebraMul p mul a b = mul a b + p • mul b a := by unfold pAlgebraMul; rfl
/-- Commutator bracket of `pAlgebraMul p mul` scales by `1 - p`. -/
@[simp] theorem commBracket_pAlgebraMul (p : k) (mul : A →ₗ[k] A →ₗ[k] A) (a b : A) :
    commBracket (pAlgebraMul p mul) a b = (1 - p) • commBracket mul a b := by
  simp only [commBracket_apply, pAlgebraMul_apply]; module
/-- Composition of `pAlgebraMul (-p)` and `pAlgebraMul p` scales `mul` by `1 - p ^ 2`. -/
theorem pAlgebraMul_neg_pAlgebraMul (p : k) (mul : A →ₗ[k] A →ₗ[k] A) :
    pAlgebraMul (-p) (pAlgebraMul p mul) = (1 - p ^ 2) • mul := by
  ext a b; simp only [pAlgebraMul_apply, LinearMap.smul_apply, smul_add, smul_smul]; module
/-- Composition of `pAlgebraMul p` and `pAlgebraMul (-p)` scales `mul` by `1 - p ^ 2`. -/
theorem pAlgebraMul_pAlgebraMul_neg (p : k) (mul : A →ₗ[k] A →ₗ[k] A) :
    pAlgebraMul p (pAlgebraMul (-p) mul) = (1 - p ^ 2) • mul := by
  simpa only [neg_neg, neg_sq] using pAlgebraMul_neg_pAlgebraMul (-p) mul
private lemma leftSymmetric_swap {mul : A →ₗ[k] A →ₗ[k] A} (hls : IsLeftSymmetric mul)
    (x y z : A) : mul x (mul y z) = mul y (mul x z) + mul (mul x y) z - mul (mul y x) z :=
  have h := sub_eq_zero.mpr (hls x y z)
  eq_of_sub_eq_zero (by simp only [mulAssociator_apply] at h; rw [← neg_zero, ← h]; abel)
/-- Moreover part of Proposition `\ref{qprenov1}` over any commutative ring (`p ≠ 1`). -/
theorem isQNovikov_pAlgebraMul {mul : A →ₗ[k] A →ₗ[k] A} (hnov : IsQNovikov (1 : k) mul)
    (p : k) (hp1 : p ≠ 1) : IsQNovikov (1 - p) (pAlgebraMul p mul) := by
  have : Nontrivial k := nontrivial_of_ne p 1 hp1
  obtain ⟨hls, hrc⟩ := (isQNovikov_one_iff mul).mp hnov; rw [isQNovikov_iff]
  refine ⟨sub_ne_zero.mpr hp1.symm, fun a b c ↦ ?_, fun a b c ↦ ?_⟩ <;>
    simp only [pAlgebraMul_apply, commBracket_apply, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply] <;>
    rw [leftSymmetric_swap hls a b c, leftSymmetric_swap hls a c b, leftSymmetric_swap hls b c a]
  · rw [hrc a c b, hrc b c a, hrc c a b]; module
  · rw [hrc a b c, hrc b a c, hrc c a b]; module

end PAlgebraCommRing

section PAlgebraField
variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

private lemma one_sub_sq_ne_zero {p : k} (hp1 : p ≠ 1) (hp_neg : p ≠ -1) : 1 - p ^ 2 ≠ 0 := by
  rw [show (1 - p ^ 2 : k) = (1 - p) * (1 + p) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hp1.symm) fun h ↦ hp_neg (eq_neg_of_add_eq_zero_right h)
/-- Remark (L868–873): Recovery of `mul` from `pAlgebraMul p mul` for `p ≠ 1, -1`. -/
theorem pAlgebraMul_neg_cancel {p : k} (hp1 : p ≠ 1) (hp_neg : p ≠ -1)
    (mul : A →ₗ[k] A →ₗ[k] A) : (1 - p ^ 2)⁻¹ • pAlgebraMul (-p) (pAlgebraMul p mul) = mul := by
  rw [pAlgebraMul_neg_pAlgebraMul, smul_smul, inv_mul_cancel₀ (one_sub_sq_ne_zero hp1 hp_neg),
    one_smul]
/-- Converse recovery of `mul` from `pAlgebraMul (-p) mul` for `p ≠ 1, -1`. -/
theorem pAlgebraMul_cancel_neg {p : k} (hp1 : p ≠ 1) (hp_neg : p ≠ -1)
    (mul : A →ₗ[k] A →ₗ[k] A) : (1 - p ^ 2)⁻¹ • pAlgebraMul p (pAlgebraMul (-p) mul) = mul := by
  rw [pAlgebraMul_pAlgebraMul_neg, smul_smul, inv_mul_cancel₀ (one_sub_sq_ne_zero hp1 hp_neg),
    one_smul]
/-- Prop `\ref{qprenov1}` (`p ≠ -1, 0, 1`, pre-Lie `mul`): `pAlgebraMul p mul` vs `1`-Novikov. -/
theorem isQPreLie_pAlgebraMul_iff {p : k} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp_neg : p ≠ -1)
    {mul : A →ₗ[k] A →ₗ[k] A} (hmul : IsQPreLie (1 : k) mul) :
    IsQPreLie (1 - p) (pAlgebraMul p mul) ↔ IsQNovikov (1 : k) mul := by
  have hls := (isQPreLie_one_iff_isLeftSymmetric mul).mp hmul; constructor
  · intro hqpre; rw [isQNovikov_one_iff]; refine ⟨hls, fun b a c ↦ ?_⟩
    let M := pAlgebraMul p mul
    have hkey : (1 - p) • (M c (M a b) - M a (M c b)) - M (commBracket M c a) b =
        (p * (1 - p ^ 2)) • (mul (mul b a) c - mul (mul b c) a) := by
      simp only [M, pAlgebraMul_apply, commBracket_apply, map_add, map_sub, map_smul,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      rw [leftSymmetric_swap hls a b c, leftSymmetric_swap hls a c b,
        leftSymmetric_swap hls b c a]; module
    rw [hqpre.eq_one c a b, sub_self] at hkey
    exact sub_eq_zero.mp ((smul_eq_zero.mp hkey.symm).resolve_left
      (mul_ne_zero hp0 (one_sub_sq_ne_zero hp1 hp_neg)))
  · intro hnov; have hrc := ((isQNovikov_one_iff mul).mp hnov).2
    have hnovp := isQNovikov_pAlgebraMul hnov p hp1
    refine (isQPreLie_iff _ _).mpr ⟨hnovp.ne_zero, hnovp.eq_one, fun a b c ↦ ?_⟩
    let M := pAlgebraMul p mul
    rw [show M (commBracket M a b) c + M (commBracket M b c) a + M (commBracket M c a) b = 0 by
      simp only [M, pAlgebraMul_apply, commBracket_apply, map_add, map_sub, map_smul,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      rw [leftSymmetric_swap hls a b c, leftSymmetric_swap hls a c b,
        leftSymmetric_swap hls b c a, hrc a b c, hrc b a c, hrc c a b]; module, smul_zero]
private lemma isQPreLie_cyclic_sum_eq_zero {q : k} (hq : q ≠ 1) {mul : A →ₗ[k] A →ₗ[k] A}
    (h : IsQPreLie q mul) (a b c : A) :
    mul (commBracket mul a b) c + mul (commBracket mul b c) a + mul (commBracket mul c a) b = 0 :=
  (smul_eq_zero.mp (h.eq_two a b c)).resolve_left (sub_ne_zero.mpr hq)
/-- Prop `\ref{qprenov2}` (`p ≠ 0, 1`, `(1 - p)`-pre-Lie `mul`): `pAlgebraMul (-p) mul`. -/
theorem isQPreLie_one_pAlgebraMul_neg_iff {p : k} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    {mul : A →ₗ[k] A →ₗ[k] A} (hmul : IsQPreLie (1 - p) mul) :
    IsQPreLie (1 : k) (pAlgebraMul (-p) mul) ↔ IsQNovikov (1 - p) mul := by
  have h1p_ne : (1 - p : k) ≠ 0 := sub_ne_zero.mpr hp1.symm
  have h1p_ne1 : (1 - p : k) ≠ 1 := fun h ↦ hp0 (sub_eq_self.mp h)
  let M := pAlgebraMul (-p) mul; let C := commBracket mul
  have hkey (a b c : A) : (1 - p) • (M (M a b) c - M a (M b c) - (M (M b a) c - M b (M a c))) =
      (p * (1 - p)) • (((1 - p) - 1) • mul c (C a b) -
        (1 - p) • (mul (mul c a) b - mul (mul c b) a)) := by
    suffices h : _ + ((1 - p) • (mul a (mul b c) - mul b (mul a c)) - mul (C a b) c)
        - p • ((1 - p) • (mul a (mul c b) - mul c (mul a b)) - mul (C a c) b)
        + p • ((1 - p) • (mul b (mul c a) - mul c (mul b a)) - mul (C b c) a)
        + p ^ 2 • (mul (C a b) c + mul (C b c) a + mul (C c a) b) = _ by
      simpa only [C, hmul.eq_one, sub_self, isQPreLie_cyclic_sum_eq_zero h1p_ne1 hmul, smul_zero,
        add_zero, sub_zero] using h
    simp only [M, C, pAlgebraMul_apply, commBracket_apply, map_add, map_sub, map_smul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]; module
  rw [isQPreLie_one_iff_isLeftSymmetric, isLeftSymmetric_iff, isQNovikov_iff]
  refine ⟨fun hls ↦ ⟨h1p_ne, hmul.eq_one, fun c a b ↦ ?_⟩, fun hnov a b c ↦ ?_⟩
  · have h := hkey a b c; rw [hls a b c, sub_self, smul_zero] at h
    exact eq_of_sub_eq_zero ((smul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hp0 h1p_ne))
  · have h := hkey a b c; rw [hnov.2.2 c a b, sub_self, smul_zero] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left h1p_ne)
/-- Prop `\ref{qprenov2}` (moreover): `(1 - p)`-Novikov gives `1`-Novikov `pAlgebraMul (-p)`. -/
theorem isQNovikov_one_pAlgebraMul_neg {p : k} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    {mul : A →ₗ[k] A →ₗ[k] A} (hmul : IsQPreLie (1 - p) mul) (hnov : IsQNovikov (1 - p) mul) :
    IsQNovikov (1 : k) (pAlgebraMul (-p) mul) := by
  have h1p_ne1 : (1 - p : k) ≠ 1 := fun h ↦ hp0 (sub_eq_self.mp h)
  have hls : IsLeftSymmetric (pAlgebraMul (-p) mul) := (isQPreLie_one_iff_isLeftSymmetric _).mp
    ((isQPreLie_one_pAlgebraMul_neg_iff hp0 hp1 hmul).mpr hnov)
  let M := pAlgebraMul (-p) mul; let C := commBracket mul
  have hcycL (x y z : A) : mul x (C y z) + mul y (C z x) + mul z (C x y) = 0 := by
    have hs : (-p) • (mul x (C y z) + mul y (C z x) + mul z (C x y)) =
        (1 - p) • (mul (C x y) z + mul (C y z) x + mul (C z x) y) := by
      rw [show (-p : k) = (1 - p) - 1 by ring, smul_add, smul_add, hnov.eq_two x y z,
        hnov.eq_two y z x, hnov.eq_two z x y]
      simp only [C, commBracket_apply, map_sub, LinearMap.sub_apply]; module
    rw [isQPreLie_cyclic_sum_eq_zero h1p_ne1 hmul, smul_zero] at hs
    exact (smul_eq_zero.mp hs).resolve_left (neg_ne_zero.mpr hp0)
  rw [isQNovikov_one_iff]; refine ⟨hls, fun a b c ↦ eq_of_sub_eq_zero ?_⟩
  suffices hkey : M (M a b) c - M (M a c) b =
      p • ((1 - p) • (mul b (mul c a) - mul c (mul b a)) - mul (C b c) a) +
      p • (mul (C a b) c + mul (C b c) a + mul (C c a) b) -
      p • (mul a (C b c) + mul b (C c a) + mul c (C a b)) -
      (((1 - p) - 1) • mul a (C b c) - (1 - p) • (mul (mul a b) c - mul (mul a c) b)) by
    rw [hkey]; dsimp only [C]
    rw [hnov.eq_one b c a, isQPreLie_cyclic_sum_eq_zero h1p_ne1 hmul a b c, hcycL a b c,
      hnov.eq_two a b c]; simp
  simp only [M, C, pAlgebraMul_apply, commBracket_apply, map_add, map_sub, map_smul,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]; module
/-- Remark (L931–937): `pAlgebraMul p mul` is `(1 - p)`-Novikov iff `mul` is `1`-Novikov. -/
theorem isQNovikov_pAlgebraMul_iff {p : k} (hp0 : p ≠ 0) (hp1 : p ≠ 1) (hp_neg : p ≠ -1)
    (hp2 : p ^ 2 - p + 1 ≠ 0) (mul : A →ₗ[k] A →ₗ[k] A) :
    IsQNovikov (1 - p) (pAlgebraMul p mul) ↔ IsQNovikov (1 : k) mul := by
  have h1p2 : (1 - p : k) ^ 2 - (1 - p) + 1 ≠ 0 := by
    rwa [show (1 - p : k) ^ 2 - (1 - p) + 1 = p ^ 2 - p + 1 by ring]
  refine ⟨fun h ↦ ?_, fun h ↦ isQNovikov_pAlgebraMul h p hp1⟩
  rw [← pAlgebraMul_neg_cancel hp1 hp_neg mul]
  exact (isQNovikov_one_pAlgebraMul_neg hp0 hp1 (isQPreLie_of_isQNovikov h1p2 h) h).smul _

end PAlgebraField

section RankOneExample
variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A]

/-- Example (L938–944): `pAlgebraMul (q - 1) (fgMul f g)` as a `fgMul` product. -/
theorem pAlgebraMul_fgMul (q : k) (f g : A →ₗ[k] k) :
    pAlgebraMul (q - 1) (fgMul f g) = fgMul (f + (q - 1) • g) (g + (q - 1) • f) := by
  ext a b; simp only [pAlgebraMul_apply, fgMul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]; module
/-- Example (L938–944): For `rank ≥ 2` and `q ≠ 0`, `fgMul f g` is $q$-Novikov iff
`(q - 1) • f + g = 0`. -/
theorem isQNovikov_fgMul_iff (hdim : 2 ≤ Module.rank k A) (q : k) (hq : q ≠ 0)
    (f g : A →ₗ[k] k) :
    IsQNovikov q (fgMul f g) ↔ (q - 1) • f + g = 0 := by
  refine ⟨fun hnov ↦ ?_, fun hfg ↦ ?_⟩
  · have hpre : IsQPreLie q (fgMul f g) :=
      (isQPreLie_iff _ _).mpr ⟨hq, hnov.eq_one, fun a b c ↦ by
        simp [commBracket_apply, fgMul_apply]; module⟩
    rcases (isQPreLie_fgMul_iff hdim q hq f g).mp hpre with rfl | hfg
    · simp only [smul_zero, zero_add]; by_contra hg0
      obtain ⟨b, hb⟩ : ∃ b : A, g b ≠ 0 := not_forall.mp fun hc ↦ hg0 (LinearMap.ext hc)
      have hle : Module.rank k (Submodule.span k ({b} : Set A)) ≤ 1 := by
        simpa using (rank_span_le ({b} : Set A)).trans (by simp)
      have hspan : Submodule.span k ({b} : Set A) ≠ ⊤ := fun htop ↦ by
        rw [htop, rank_top] at hle; exact not_lt_of_ge hle (lt_of_lt_of_le (by norm_num) hdim)
      obtain ⟨c, hc⟩ := not_forall.mp fun hcon ↦ hspan (Submodule.eq_top_iff'.mpr hcon)
      have heq := hnov.eq_two b b c
      simp only [commBracket_apply, fgMul_apply, LinearMap.zero_apply, zero_smul, zero_add,
        map_sub, map_smul, LinearMap.smul_apply, smul_sub, smul_smul] at heq
      have hdiff : (g b * g b) • c = (g b * g c) • b := eq_of_sub_eq_zero <| by
        rw [mul_comm (g c) (g b)] at heq; rw [← sub_eq_zero.mpr heq.symm]; module
      have hc' := Submodule.smul_mem _ (g b * g b)⁻¹
        (hdiff ▸ Submodule.smul_mem _ (g b * g c) (Submodule.subset_span (Set.mem_singleton b)))
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hb hb), one_smul] at hc'; exact hc hc'
    · exact hfg
  · have hpre := (isQPreLie_fgMul_iff hdim q hq f g).mpr (Or.inr hfg)
    have hga : ∀ x : A, g x = (1 - q) * f x := fun x ↦ by
      have hx := LinearMap.congr_fun hfg x
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at hx
      exact (eq_neg_of_add_eq_zero_right hx).trans (by ring)
    refine ⟨hq, hpre.eq_one, fun a b c ↦ eq_of_sub_eq_zero ?_⟩
    simp only [commBracket_apply, map_sub, fgMul_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, hga]; module
/-- Example (L938–944): For `2 ≤ Module.rank k A`, `fgMul f g` is `1`-Novikov iff `g = 0`. -/
theorem isQNovikov_one_fgMul_iff (hdim : 2 ≤ Module.rank k A) (f g : A →ₗ[k] k) :
    IsQNovikov (1 : k) (fgMul f g) ↔ g = 0 := by
  rw [isQNovikov_fgMul_iff hdim (1 : k) one_ne_zero, sub_self, zero_smul, zero_add]

end RankOneExample

section BracketCore
variable {k U : Type*} [CommRing k] [AddCommGroup U] [Module k U]

private lemma isLieBracket_isLieAdmissible {br : U →ₗ[k] U →ₗ[k] U}
    (h : LinearMap.IsLieBracket br) : IsLieAdmissible br := fun u v w ↦ by
  have hcomm : ∀ x y : U, commBracket br x y = (2 : k) • br x y := fun x y ↦ by
    rw [commBracket_apply, h.skew x y, sub_neg_eq_add, ← two_smul k]
  rw [show cyclicSum (fun x y z ↦ commBracket br x (commBracket br y z)) u v w =
      (2 : k) • ((2 : k) • cyclicSum (fun x y z ↦ br x (br y z)) u v w) by
    simp only [cyclicSum_apply, hcomm, map_smul]; module, h.2 u v w, smul_zero, smul_zero]

private lemma cyclicSum_br_rotate (br : U →ₗ[k] U →ₗ[k] U) (x y z : U) :
    cyclicSum (fun u v w ↦ br u (br v w)) x y z =
      cyclicSum (fun u v w ↦ br u (br v w)) y z x := by simp only [cyclicSum_apply]; abel
private lemma cyclicSum_br_add_left (br : U →ₗ[k] U →ₗ[k] U) (x₁ x₂ y z : U) :
    cyclicSum (fun u v w ↦ br u (br v w)) (x₁ + x₂) y z = cyclicSum (fun u v w ↦ br u (br v w))
      x₁ y z + cyclicSum (fun u v w ↦ br u (br v w)) x₂ y z := by
  simp only [cyclicSum_apply, map_add, LinearMap.add_apply]; abel
private lemma isLieBracket_jacobi_of_tmul {U' V' : Type*} [AddCommGroup U'] [Module k U']
    [AddCommGroup V'] [Module k V'] (br : (U' ⊗[k] V') →ₗ[k] (U' ⊗[k] V') →ₗ[k] (U' ⊗[k] V'))
    (ht : ∀ (a b c : U') (P Q R : V'),
      cyclicSum (fun x y z ↦ br x (br y z)) (a ⊗ₜ[k] P) (b ⊗ₜ[k] Q) (c ⊗ₜ[k] R) = 0)
    (x y z : U' ⊗[k] V') : cyclicSum (fun u v w ↦ br u (br v w)) x y z = 0 := by
  have hl : ∀ {y' z'} (_ : ∀ a P, cyclicSum (fun u v w ↦ br u (br v w)) (a ⊗ₜ[k] P) y' z' = 0)
      (x' : U' ⊗[k] V'), cyclicSum (fun u v w ↦ br u (br v w)) x' y' z' = 0 := fun H x' ↦ by
    induction x' using TensorProduct.inductionOn with
    | tmul a P => exact H a P
    | add _ _ h₁ h₂ => rw [cyclicSum_br_add_left, h₁, h₂, add_zero]
  refine hl (fun a P ↦ ?_) x; rw [cyclicSum_br_rotate]
  refine hl (fun b Q ↦ ?_) y; rw [cyclicSum_br_rotate]
  refine hl (fun c R ↦ ?_) z; rw [cyclicSum_br_rotate]; exact ht a b c P Q R
private lemma tmul_add_swap {U' V' : Type*} [AddCommGroup U'] [Module k U'] [AddCommGroup V']
    [Module k V'] (br : (U' ⊗[k] V') →ₗ[k] (U' ⊗[k] V') →ₗ[k] (U' ⊗[k] V'))
    (ht : ∀ a b P Q, br (a ⊗ₜ[k] P) (b ⊗ₜ[k] Q) + br (b ⊗ₜ[k] Q) (a ⊗ₜ[k] P) = 0)
    (x y : U' ⊗[k] V') : br x y + br y x = 0 :=
  LinearMap.congr_fun (LinearMap.congr_fun (show br + br.flip = 0 from
    TensorProduct.ext' fun a P ↦ TensorProduct.ext' fun b Q ↦ ht a b P Q) x) y
private lemma tmul_self_eq_zero {U' V' : Type*} [AddCommGroup U'] [Module k U'] [AddCommGroup V']
    [Module k V'] (br : (U' ⊗[k] V') →ₗ[k] (U' ⊗[k] V') →ₗ[k] (U' ⊗[k] V'))
    (hswap : ∀ x y, br x y + br y x = 0) (ht : ∀ a P, br (a ⊗ₜ[k] P) (a ⊗ₜ[k] P) = 0)
    (x : U' ⊗[k] V') : br x x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a P => exact ht a P
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, zero_add, add_zero]; exact hswap x₂ x₁
private lemma four_smul_cyclicSum_eq_zero_of_isLieAdmissible {br : U →ₗ[k] U →ₗ[k] U}
    (hself : ∀ u : U, br u u = 0) (hadm : IsLieAdmissible br) (u v w : U) :
    (4 : k) • cyclicSum (fun x y z ↦ br x (br y z)) u v w = 0 := by
  have hcomm : ∀ x y : U, commBracket br x y = (2 : k) • br x y := fun x y ↦ by
    rw [commBracket_apply, bracket_skew_of_self hself x y, sub_neg_eq_add, ← two_smul k]
  rw [show (4 : k) • cyclicSum (fun x y z ↦ br x (br y z)) u v w =
      cyclicSum (fun x y z ↦ commBracket br x (commBracket br y z)) u v w by
    simp only [cyclicSum_apply, hcomm, map_smul]; module, hadm u v w]

end BracketCore

/-- Over `(2 : F) ≠ 0`, an alternating bracket is `IsLieBracket` iff `IsLieAdmissible`. -/
theorem isLieBracket_iff_isLieAdmissible {F U : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    [AddCommGroup U] [Module F U] {br : U →ₗ[F] U →ₗ[F] U} (hself : ∀ u : U, br u u = 0) :
    IsLieBracket br ↔ IsLieAdmissible br := by
  refine ⟨isLieBracket_isLieAdmissible, fun hadm ↦ ⟨hself, fun u v w ↦ ?_⟩⟩
  have h4 := four_smul_cyclicSum_eq_zero_of_isLieAdmissible hself hadm u v w
  rw [show (4 : F) = 2 * 2 by ring] at h4
  simpa only [cyclicSum_apply] using (smul_eq_zero.mp h4).resolve_left (mul_ne_zero h2 h2)

section BalinskiiNovikovRing
variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

/-- Balinskii–Novikov bracket (`\ref{pro-corr}`, `\cite{BN}`) on `A ⊗[k] LaurentPolynomial k`. -/
noncomputable def balinskiiNovikovBracket (mul : A →ₗ[k] A →ₗ[k] A) :
    (A ⊗[k] LaurentPolynomial k) →ₗ[k] (A ⊗[k] LaurentPolynomial k) →ₗ[k]
      (A ⊗[k] LaurentPolynomial k) :=
  TensorProduct.map₂ mul
      (LinearMap.mul k (LaurentPolynomial k) ∘ₗ (LaurentPolynomial.derivative (R := k))) -
    TensorProduct.map₂ mul.flip
      ((LinearMap.mul k (LaurentPolynomial k)).compl₂ (LaurentPolynomial.derivative (R := k)))
/-- Evaluation of `balinskiiNovikovBracket` on pure tensors `a ⊗ₜ P` and `b ⊗ₜ Q`. -/
theorem balinskiiNovikovBracket_tmul (mul : A →ₗ[k] A →ₗ[k] A) (a b : A)
    (P Q : LaurentPolynomial k) : balinskiiNovikovBracket mul (a ⊗ₜ[k] P) (b ⊗ₜ[k] Q) =
      mul a b ⊗ₜ[k] (LaurentPolynomial.derivative P * Q) -
        mul b a ⊗ₜ[k] (P * LaurentPolynomial.derivative Q) := by
  simp [balinskiiNovikovBracket, TensorProduct.map₂_apply_tmul]
/-- Monomial formula for `balinskiiNovikovBracket` (Proposition `\ref{pro-corr}`). -/
@[simp] theorem balinskiiNovikovBracket_tmul_T (mul : A →ₗ[k] A →ₗ[k] A) (a b : A) (m n : ℤ) :
    balinskiiNovikovBracket mul (a ⊗ₜ[k] (LaurentPolynomial.T (R := k) m))
        (b ⊗ₜ[k] (LaurentPolynomial.T (R := k) n)) =
      ((m : k) • mul a b - (n : k) • mul b a) ⊗ₜ[k] LaurentPolynomial.T (R := k) (m + n - 1) := by
  have hT : ∀ i j : ℤ, (i : LaurentPolynomial k) * LaurentPolynomial.T (i - 1) *
      LaurentPolynomial.T j = (i : k) • LaurentPolynomial.T (R := k) (i + j - 1) := fun i j ↦ by
    rw [mul_assoc, ← LaurentPolynomial.T_add, show i - 1 + j = i + j - 1 by abel,
      ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul k]
  rw [balinskiiNovikovBracket_tmul, LaurentPolynomial.derivative_T,
    LaurentPolynomial.derivative_T, hT m n, mul_left_comm, mul_comm (LaurentPolynomial.T m),
    ← mul_assoc, hT n m, add_comm n m, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
    TensorProduct.sub_tmul]
/-- Skew-symmetry sum `[x, y] + [y, x] = 0` for `balinskiiNovikovBracket`. -/
theorem balinskiiNovikovBracket_add_swap (mul : A →ₗ[k] A →ₗ[k] A)
    (x y : A ⊗[k] LaurentPolynomial k) :
    balinskiiNovikovBracket mul x y + balinskiiNovikovBracket mul y x = 0 :=
  tmul_add_swap (balinskiiNovikovBracket mul) (fun a b P Q ↦ by
    simp only [balinskiiNovikovBracket_tmul, mul_comm (LaurentPolynomial.derivative P) Q,
      mul_comm P (LaurentPolynomial.derivative Q)]; abel) x y
/-- Alternating property `[x, x] = 0` for `balinskiiNovikovBracket`. -/
theorem balinskiiNovikovBracket_self (mul : A →ₗ[k] A →ₗ[k] A)
    (x : A ⊗[k] LaurentPolynomial k) : balinskiiNovikovBracket mul x x = 0 :=
  tmul_self_eq_zero (balinskiiNovikovBracket mul) (balinskiiNovikovBracket_add_swap mul)
    (fun a P ↦ by rw [balinskiiNovikovBracket_tmul, mul_comm _ P, sub_self]) x
private noncomputable def extractLaurentCoeff (m : ℤ) :
    (A ⊗[k] LaurentPolynomial k) →ₗ[k] A :=
  let cm : LaurentPolynomial k →ₗ[k] k :=
    ⟨⟨fun f ↦ f.coeff m, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
  TensorProduct.lift ((LinearMap.lsmul k A).flip.compl₂ cm)
private lemma extractLaurentCoeff_tmul (m : ℤ) (a : A) (f : LaurentPolynomial k) :
    extractLaurentCoeff m (a ⊗ₜ[k] f) = f.coeff m • a := by simp [extractLaurentCoeff]; rfl
private lemma jacobi_balinskiiNovikovBracket_tmul_T {mul : A →ₗ[k] A →ₗ[k] A}
    (hnov : IsQNovikov (1 : k) mul) (a b c : A) (m n l : ℤ) :
    cyclicSum (fun x y z ↦ balinskiiNovikovBracket mul x (balinskiiNovikovBracket mul y z))
      (a ⊗ₜ[k] (LaurentPolynomial.T (R := k) m)) (b ⊗ₜ[k] (LaurentPolynomial.T (R := k) n))
      (c ⊗ₜ[k] (LaurentPolynomial.T (R := k) l)) = 0 := by
  have : Nontrivial k := nontrivial_of_ne 1 0 hnov.ne_zero
  obtain ⟨hls, hrc⟩ := (isQNovikov_one_iff mul).mp hnov
  simp only [cyclicSum_apply, balinskiiNovikovBracket_tmul_T, TensorProduct.sub_tmul,
    ← TensorProduct.smul_tmul', map_sub, map_smul]
  rw [show m + (n + l - 1) - 1 = m + n + l - 2 by abel,
    show n + (l + m - 1) - 1 = m + n + l - 2 by abel,
    show l + (m + n - 1) - 1 = m + n + l - 2 by abel]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one, TensorProduct.smul_tmul',
    ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul]
  trans (0 : A) ⊗ₜ[k] LaurentPolynomial.T (R := k) (m + n + l - 2)
  · congr 1; rw [leftSymmetric_swap hls a b c, leftSymmetric_swap hls a c b,
      leftSymmetric_swap hls b c a, hrc a b c, hrc b a c, hrc c a b]; module
  · exact TensorProduct.zero_tmul _ _
private lemma jacobi_balinskiiNovikovBracket_tmul {mul : A →ₗ[k] A →ₗ[k] A}
    (hnov : IsQNovikov (1 : k) mul) (a b c : A) (P Q R : LaurentPolynomial k) :
    cyclicSum (fun x y z ↦ balinskiiNovikovBracket mul x (balinskiiNovikovBracket mul y z))
      (a ⊗ₜ[k] P) (b ⊗ₜ[k] Q) (c ⊗ₜ[k] R) = 0 := by
  let br := balinskiiNovikovBracket mul
  have hind {y' z'} (H : ∀ u m, cyclicSum (fun x y z ↦ br x (br y z))
      (u ⊗ₜ[k] (LaurentPolynomial.T (R := k) m)) y' z' = 0) (u : A) (S : LaurentPolynomial k) :
      cyclicSum (fun x y z ↦ br x (br y z)) (u ⊗ₜ[k] S) y' z' = 0 := by
    induction S using LaurentPolynomial.induction_on' generalizing u with
    | add _ _ h₁ h₂ => rw [TensorProduct.tmul_add, cyclicSum_br_add_left, h₁, h₂, add_zero]
    | C_mul_T m r =>
      rw [← LaurentPolynomial.smul_eq_C_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      exact H (r • u) m
  refine hind (fun a' m ↦ ?_) a P; rw [cyclicSum_br_rotate]
  refine hind (fun b' n ↦ ?_) b Q; rw [cyclicSum_br_rotate]
  refine hind (fun c' l ↦ ?_) c R; rw [cyclicSum_br_rotate]
  exact jacobi_balinskiiNovikovBracket_tmul_T hnov a' b' c' m n l
/-- Prop `\ref{pro-corr}` (forward): `1`-Novikov `mul` gives a Lie bracket on Laurent polys. -/
theorem isLieBracket_balinskiiNovikovBracket_of_isQNovikov {mul : A →ₗ[k] A →ₗ[k] A}
    (hnov : IsQNovikov (1 : k) mul) : IsLieBracket (balinskiiNovikovBracket mul) :=
  ⟨balinskiiNovikovBracket_self mul, isLieBracket_jacobi_of_tmul (balinskiiNovikovBracket mul)
    (jacobi_balinskiiNovikovBracket_tmul hnov)⟩
/-- Forward direction of Proposition `\ref{pro-corr}` stated via `IsLieAdmissible`. -/
theorem isLieAdmissible_balinskiiNovikovBracket_of_isQNovikov {mul : A →ₗ[k] A →ₗ[k] A}
    (hnov : IsQNovikov (1 : k) mul) : IsLieAdmissible (balinskiiNovikovBracket mul) :=
  isLieBracket_isLieAdmissible (isLieBracket_balinskiiNovikovBracket_of_isQNovikov hnov)

end BalinskiiNovikovRing

/-- Prop `\ref{pro-corr}` (converse, `(2 : F) ≠ 0`): Jacobi gives `1`-Novikov. -/
theorem isQNovikov_of_isLieBracket_balinskiiNovikovBracket {F A : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) [AddCommGroup A] [Module F A] {mul : A →ₗ[F] A →ₗ[F] A}
    (hbr : IsLieBracket (balinskiiNovikovBracket mul)) : IsQNovikov (1 : F) mul := by
  let T := LaurentPolynomial.T (R := F); rw [isQNovikov_one_iff, isLeftSymmetric_iff]
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · have h0 := congrArg (extractLaurentCoeff 0)
      (hbr.2 (a ⊗ₜ[F] T 1) (b ⊗ₜ[F] T 1) (c ⊗ₜ[F] T 0))
    simp only [T, cyclicSum_apply, balinskiiNovikovBracket_tmul_T, Int.cast_one, Int.cast_zero,
      one_smul, zero_smul, sub_zero, zero_sub, map_neg, map_add, extractLaurentCoeff_tmul,
      TensorProduct.neg_tmul, LaurentPolynomial.T_apply, map_zero] at h0
    norm_num at h0; exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h0]; abel)
  · have h0 := congrArg (extractLaurentCoeff 0)
      (hbr.2 (c ⊗ₜ[F] T 0) (b ⊗ₜ[F] T 0) (a ⊗ₜ[F] T 2))
    simp only [T, cyclicSum_apply, balinskiiNovikovBracket_tmul_T, Int.cast_zero, Int.cast_ofNat,
      zero_smul, zero_sub, sub_zero, map_neg, map_add, map_smul, extractLaurentCoeff_tmul,
      TensorProduct.neg_tmul, ← TensorProduct.smul_tmul', TensorProduct.zero_tmul,
      LaurentPolynomial.T_apply, map_zero] at h0; norm_num at h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp (show (2 : F) • (mul (mul a b) c - mul (mul a c) b) =
      0 by rw [← h0]; module)).resolve_left h2)
/-- Converse of Proposition `\ref{pro-corr}` from `IsLieAdmissible`. -/
theorem isQNovikov_of_isLieAdmissible_balinskiiNovikovBracket {F A : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) [AddCommGroup A] [Module F A] {mul : A →ₗ[F] A →ₗ[F] A}
    (hadm : IsLieAdmissible (balinskiiNovikovBracket mul)) : IsQNovikov (1 : F) mul :=
  isQNovikov_of_isLieBracket_balinskiiNovikovBracket h2
    ((isLieBracket_iff_isLieAdmissible h2 (balinskiiNovikovBracket_self mul)).mpr hadm)
/-- Prop `\ref{pro-corr}` (`(2 : F) ≠ 0`): `balinskiiNovikovBracket` Lie iff `1`-Novikov. -/
theorem isLieBracket_balinskiiNovikovBracket_iff {F A : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    [AddCommGroup A] [Module F A] (mul : A →ₗ[F] A →ₗ[F] A) :
    IsLieBracket (balinskiiNovikovBracket mul) ↔ IsQNovikov (1 : F) mul :=
  ⟨isQNovikov_of_isLieBracket_balinskiiNovikovBracket h2,
    isLieBracket_balinskiiNovikovBracket_of_isQNovikov⟩
/-- Proposition `\ref{pro-corr}` in terms of `IsLieAdmissible`. -/
theorem isLieAdmissible_balinskiiNovikovBracket_iff {F A : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    [AddCommGroup A] [Module F A] (mul : A →ₗ[F] A →ₗ[F] A) :
    IsLieAdmissible (balinskiiNovikovBracket mul) ↔ IsQNovikov (1 : F) mul :=
  (isLieBracket_iff_isLieAdmissible h2 (balinskiiNovikovBracket_self mul)).symm.trans
    (isLieBracket_balinskiiNovikovBracket_iff h2 mul)

section PLaurentRing
variable {k A : Type*} [CommRing k] [AddCommGroup A] [Module k A]

/-- Parametric Laurent bracket (Corollary `\ref{construct1}`) on `A ⊗[k] LaurentPolynomial k`. -/
noncomputable def pLaurentBracket (p : k) (mul : A →ₗ[k] A →ₗ[k] A) :
    (A ⊗[k] LaurentPolynomial k) →ₗ[k] (A ⊗[k] LaurentPolynomial k) →ₗ[k]
      (A ⊗[k] LaurentPolynomial k) :=
  balinskiiNovikovBracket (pAlgebraMul (-p) mul)
/-- Definitional unfolding of `pLaurentBracket`. -/
theorem pLaurentBracket_def (p : k) (mul : A →ₗ[k] A →ₗ[k] A) :
    pLaurentBracket p mul = balinskiiNovikovBracket (pAlgebraMul (-p) mul) := by
  unfold pLaurentBracket; rfl
/-- Monomial evaluation formula for `pLaurentBracket` (Corollary `\ref{construct1}`). -/
@[simp] theorem pLaurentBracket_tmul_T (p : k) (mul : A →ₗ[k] A →ₗ[k] A) (a b : A) (m n : ℤ) :
    pLaurentBracket p mul (a ⊗ₜ[k] (LaurentPolynomial.T (R := k) m))
        (b ⊗ₜ[k] (LaurentPolynomial.T (R := k) n)) = (((m : k) + p * (n : k)) • mul a b -
      (p * (m : k) + (n : k)) • mul b a) ⊗ₜ[k] LaurentPolynomial.T (R := k) (m + n - 1) := by
  rw [pLaurentBracket_def, balinskiiNovikovBracket_tmul_T]; congr 1
  simp only [pAlgebraMul_apply]; module
/-- Skew-symmetry sum for `pLaurentBracket`. -/
theorem pLaurentBracket_add_swap (p : k) (mul : A →ₗ[k] A →ₗ[k] A)
    (x y : A ⊗[k] LaurentPolynomial k) :
    pLaurentBracket p mul x y + pLaurentBracket p mul y x = 0 :=
  balinskiiNovikovBracket_add_swap (pAlgebraMul (-p) mul) x y
/-- Alternating property for `pLaurentBracket`. -/
theorem pLaurentBracket_self (p : k) (mul : A →ₗ[k] A →ₗ[k] A)
    (x : A ⊗[k] LaurentPolynomial k) : pLaurentBracket p mul x x = 0 :=
  balinskiiNovikovBracket_self (pAlgebraMul (-p) mul) x

end PLaurentRing

section Construct1Field
variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A]

/-- Corollary `\ref{construct1}` (L955–980, forward, `p ≠ 0, 1`, `p ^ 2 - p + 1 ≠ 0`). -/
theorem isLieBracket_pLaurentBracket_of_isQNovikov {p : F} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hp2 : p ^ 2 - p + 1 ≠ 0) {mul : A →ₗ[F] A →ₗ[F] A} (hnov : IsQNovikov (1 - p) mul) :
    IsLieBracket (pLaurentBracket p mul) :=
  isLieBracket_balinskiiNovikovBracket_of_isQNovikov <|
    isQNovikov_one_pAlgebraMul_neg hp0 hp1 (isQPreLie_of_isQNovikov
      (by rw [show (1 - p : F) ^ 2 - (1 - p) + 1 = p ^ 2 - p + 1 by ring]; exact hp2) hnov) hnov
/-- Corollary `\ref{construct1}` (L955–980, converse, `(2 : F) ≠ 0`, `p ≠ 1, -1`). -/
theorem isQNovikov_of_isLieBracket_pLaurentBracket (h2 : (2 : F) ≠ 0) {p : F}
    (hp1 : p ≠ 1) (hp_neg : p ≠ -1) {mul : A →ₗ[F] A →ₗ[F] A}
    (hbr : IsLieBracket (pLaurentBracket p mul)) : IsQNovikov (1 - p) mul := by
  have hnov1 := isQNovikov_of_isLieBracket_balinskiiNovikovBracket h2 hbr
  rw [← pAlgebraMul_cancel_neg hp1 hp_neg mul]
  exact (isQNovikov_pAlgebraMul hnov1 p hp1).smul (1 - p ^ 2)⁻¹
/-- Converse of Corollary `\ref{construct1}` from `IsLieAdmissible` for all `p ≠ 1, -1`. -/
theorem isQNovikov_of_isLieAdmissible_pLaurentBracket (h2 : (2 : F) ≠ 0) {p : F}
    (hp1 : p ≠ 1) (hp_neg : p ≠ -1) {mul : A →ₗ[F] A →ₗ[F] A}
    (hadm : IsLieAdmissible (pLaurentBracket p mul)) : IsQNovikov (1 - p) mul :=
  isQNovikov_of_isLieBracket_pLaurentBracket h2 hp1 hp_neg
    ((isLieBracket_iff_isLieAdmissible h2 (pLaurentBracket_self p mul)).mpr hadm)
/-- Corollary `\ref{construct1}` (L955–980, iff, `(2 : F) ≠ 0`, `p ≠ -1, 0, 1`,
`p ^ 2 - p + 1 ≠ 0`). -/
theorem isLieBracket_pLaurentBracket_iff (h2 : (2 : F) ≠ 0) {p : F} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) (hp_neg : p ≠ -1) (hp2 : p ^ 2 - p + 1 ≠ 0) (mul : A →ₗ[F] A →ₗ[F] A) :
    IsLieBracket (pLaurentBracket p mul) ↔ IsQNovikov (1 - p) mul :=
  ⟨isQNovikov_of_isLieBracket_pLaurentBracket h2 hp1 hp_neg,
    isLieBracket_pLaurentBracket_of_isQNovikov hp0 hp1 hp2⟩
/-- Corollary `\ref{construct1}` (L955–980) in terms of `IsLieAdmissible`. -/
theorem isLieAdmissible_pLaurentBracket_iff (h2 : (2 : F) ≠ 0) {p : F} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) (hp_neg : p ≠ -1) (hp2 : p ^ 2 - p + 1 ≠ 0) (mul : A →ₗ[F] A →ₗ[F] A) :
    IsLieAdmissible (pLaurentBracket p mul) ↔ IsQNovikov (1 - p) mul :=
  (isLieBracket_iff_isLieAdmissible h2 (pLaurentBracket_self p mul)).symm.trans
    (isLieBracket_pLaurentBracket_iff h2 hp0 hp1 hp_neg hp2 mul)

end Construct1Field

section SharpnessWitnessesLaurent
variable {k : Type*} [CommRing k]

/-- Sharpness witness (`p = -1`) for the `p ≠ -1` hypothesis in Corollary `\ref{construct1}`
(`q-pre-Lie_algebras-11-13-Final-1.tex`, Section 2.3, L955–961) on `Fin 2 → k`. -/
def pLaurentNegOneCounterMul : (Fin 2 → k) →ₗ[k] (Fin 2 → k) →ₗ[k] (Fin 2 → k) where
  toFun x :=
    { toFun := fun y i ↦ match i with | 0 => x 0 * y 0 | 1 => x 0 * y 1 - x 1 * y 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring
/-- Coordinate formula for `pLaurentNegOneCounterMul`. -/
@[simp] theorem pLaurentNegOneCounterMul_apply (x y : Fin 2 → k) (i : Fin 2) :
    pLaurentNegOneCounterMul x y i =
      match i with | 0 => x 0 * y 0 | 1 => x 0 * y 1 - x 1 * y 0 := by
  unfold pLaurentNegOneCounterMul; rfl
/-- At `p = -1`, `pAlgebraMul 1 pLaurentNegOneCounterMul` is `1`-Novikov. -/
theorem isQNovikov_one_pAlgebraMul_negOneCounter [Nontrivial k] :
    IsQNovikov (1 : k) (pAlgebraMul (-(-1 : k)) (pLaurentNegOneCounterMul (k := k))) := by
  rw [isQNovikov_one_iff, isLeftSymmetric_iff]
  refine ⟨fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_⟩ <;> (ext i; fin_cases i <;> simp <;> ring)
/-- At `p = -1`, `pLaurentBracket (-1) pLaurentNegOneCounterMul` is a Lie bracket. -/
theorem isLieBracket_pLaurentBracket_negOneCounter :
    IsLieBracket (pLaurentBracket (-1 : k) (pLaurentNegOneCounterMul (k := k))) := by
  rcases subsingleton_or_nontrivial k with _ | _
  · have h0 : ∀ x : (Fin 2 → k) ⊗[k] LaurentPolynomial k, x = 0 := fun x ↦ by
      rw [← one_smul k x, Subsingleton.elim (1 : k) 0, zero_smul]
    exact ⟨fun x ↦ h0 _, fun _ _ _ ↦ h0 _⟩
  · exact isLieBracket_balinskiiNovikovBracket_of_isQNovikov
      isQNovikov_one_pAlgebraMul_negOneCounter
/-- Sharpness witness (`p = -1`): for `(2 : k) ≠ 0`, `pLaurentNegOneCounterMul` is not
`2`-Novikov, showing `p ≠ -1` is necessary for the converse of Corollary `\ref{construct1}`. -/
theorem not_isQNovikov_pLaurentNegOneCounterMul (h2 : (2 : k) ≠ 0) :
    ¬ IsQNovikov (1 - (-1 : k)) (pLaurentNegOneCounterMul (k := k)) := fun h ↦ by
  have heq := congrFun (h.eq_one (fun i ↦ if i = 0 then 1 else 0)
    (fun i ↦ if i = 1 then 1 else 0) (fun i ↦ if i = 0 then 1 else 0)) 1
  simp only [Pi.smul_apply, Pi.sub_apply, commBracket_apply, pLaurentNegOneCounterMul_apply,
    smul_eq_mul] at heq; norm_num at heq; exact h2 heq
/-- Rational sharpness witness showing `p ≠ -1` is necessary for the converse of Corollary
`\ref{construct1}` (`q-pre-Lie_algebras-11-13-Final-1.tex`, Section 2.3, L955–961). -/
theorem pLaurentNegOneCounterMul_rat_sharpness :
    IsLieAdmissible (pLaurentBracket (-1 : ℚ) (pLaurentNegOneCounterMul (k := ℚ))) ∧
      ¬ IsQNovikov (1 - (-1 : ℚ)) (pLaurentNegOneCounterMul (k := ℚ)) :=
  ⟨isLieBracket_isLieAdmissible isLieBracket_pLaurentBracket_negOneCounter,
    not_isQNovikov_pLaurentNegOneCounterMul (by norm_num)⟩
/-- Explicit 7D multiplication (`Fin 7 → k`) giving sharpness witnesses for `p ^ 2 - p + 1 ≠ 0`
(`q-pre-Lie_algebras-11-13-Final-1.tex`, Section 2.3, L840–842, L955–961, L1018–1038). -/
def quadRootCounterMul (p : k) : (Fin 7 → k) →ₗ[k] (Fin 7 → k) →ₗ[k] (Fin 7 → k) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 3 => x 1 * y 2 | 4 => x 2 * y 0 | 5 => x 0 * y 1
        | 6 => x 0 * y 3 + x 1 * y 4 + x 2 * y 5 + (1 - p) * (x 3 * y 0 + x 4 * y 1 + x 5 * y 2)
        | _ => 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' _ _ := by ext y i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext y i; fin_cases i <;> simp <;> ring
/-- Coordinate formula for `quadRootCounterMul`. -/
@[simp] theorem quadRootCounterMul_apply (p : k) (x y : Fin 7 → k) (i : Fin 7) :
    quadRootCounterMul p x y i = match i with
      | 3 => x 1 * y 2 | 4 => x 2 * y 0 | 5 => x 0 * y 1
      | 6 => x 0 * y 3 + x 1 * y 4 + x 2 * y 5 + (1 - p) * (x 3 * y 0 + x 4 * y 1 + x 5 * y 2)
      | _ => 0 := by unfold quadRootCounterMul; rfl
/-- Whenever `p ^ 2 - p + 1 = 0`, `quadRootCounterMul p` is `(1 - p)`-Novikov. -/
theorem isQNovikov_quadRootCounterMul [Nontrivial k] {p : k} (hp2 : p ^ 2 - p + 1 = 0) :
    IsQNovikov (1 - p) (quadRootCounterMul p) := by
  have hp1 : 1 - p ≠ 0 := fun h ↦ one_ne_zero (by linear_combination hp2 + p * h)
  refine (isQNovikov_iff _ _).mpr ⟨hp1, fun x y z ↦ by
      (ext i; fin_cases i <;> simp [commBracket_apply]); ring, fun x y z ↦ by
    ext i; fin_cases i <;>
      (dsimp; simp only [commBracket_apply, quadRootCounterMul_apply, Pi.sub_apply]; ring_nf)
    rw [show p ^ 2 = p - 1 by linear_combination hp2]; ring⟩
/-- Sharpness of Prop `\ref{qpretoqnov}` (`(3 : k) ≠ 0`): `quadRootCounterMul p` not pre-Lie. -/
theorem not_isQPreLie_quadRootCounterMul (h3 : (3 : k) ≠ 0) {p : k}
    (hp2 : p ^ 2 - p + 1 = 0) : ¬ IsQPreLie (1 - p) (quadRootCounterMul p) := fun hpre ↦ by
  have heq := congrFun (hpre.eq_two (fun i ↦ if i = 0 then 1 else 0)
    (fun i ↦ if i = 1 then 1 else 0) (fun i ↦ if i = 2 then 1 else 0)) 6
  simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, commBracket_apply,
    quadRootCounterMul_apply, smul_eq_mul] at heq
  norm_num at heq; exact h3 (by linear_combination heq + 3 * hp2)
private lemma quadRoot_sharpness_absurd [IsDomain k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0)
    {p : k} (hp2 : p ^ 2 - p + 1 = 0) (hc : (4 : k) = 0 ∨ 12 * (p - 1) = 0) : False :=
  hc.elim (fun h40 ↦ mul_ne_zero h2 h2 (by linear_combination h40)) fun hc ↦
    have hp1 : p - 1 ≠ 0 := fun h ↦ one_ne_zero (by linear_combination hp2 - p * h)
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) hp1 (by linear_combination hc)
/-- Sharpness witness (`p ^ 2 - p + 1 = 0`) for Corollary `\ref{construct1}` (`L955–961`,
`IsLieAdmissible` negation). -/
theorem not_isLieAdmissible_pLaurentBracket_quadRootCounterMul [IsDomain k] (h2 : (2 : k) ≠ 0)
    (h3 : (3 : k) ≠ 0) {p : k} (hp2 : p ^ 2 - p + 1 = 0) :
    ¬ IsLieAdmissible (pLaurentBracket p (quadRootCounterMul p)) := fun hadm ↦ by
  let e (j : Fin 7) : Fin 7 → k := fun i ↦ if i = j then 1 else 0
  have h4 := four_smul_cyclicSum_eq_zero_of_isLieAdmissible
    (pLaurentBracket_self p (quadRootCounterMul p)) hadm
    (e 0 ⊗ₜ[k] (LaurentPolynomial.T (R := k) 0)) (e 1 ⊗ₜ[k] (LaurentPolynomial.T (R := k) 1))
    (e 2 ⊗ₜ[k] (LaurentPolynomial.T (R := k) 2))
  have hcoord := congrFun (congrArg (extractLaurentCoeff 1) h4) 6
  simp only [e, cyclicSum_apply, pLaurentBracket_tmul_T, Int.cast_zero, Int.cast_one,
    Int.cast_ofNat, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_add,
    extractLaurentCoeff_tmul, LaurentPolynomial.T_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.zero_apply, quadRootCounterMul_apply, smul_eq_mul, map_zero] at hcoord
  norm_num at hcoord
  exact quadRoot_sharpness_absurd h2 h3 hp2
    (hcoord.imp id fun hc ↦ by linear_combination hc - (2 * p + 10) * hp2)
/-- Sharpness witness (`p ^ 2 - p + 1 = 0`) for Corollary `\ref{construct1}` (`L955–961`,
`IsLieBracket` negation). -/
theorem not_isLieBracket_pLaurentBracket_quadRootCounterMul [IsDomain k] (h2 : (2 : k) ≠ 0)
    (h3 : (3 : k) ≠ 0) {p : k} (hp2 : p ^ 2 - p + 1 = 0) :
    ¬ IsLieBracket (pLaurentBracket p (quadRootCounterMul p)) :=
  fun hbr ↦ not_isLieAdmissible_pLaurentBracket_quadRootCounterMul h2 h3 hp2
    (isLieBracket_isLieAdmissible hbr)
/-- Primitive sixth root of unity `(1 + i * sqrt 3) / 2` in `ℂ` satisfying `p ^ 2 - p + 1 = 0`. -/
noncomputable def quadRootComplexP : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
/-- Verification that `quadRootComplexP ^ 2 - quadRootComplexP + 1 = 0`. -/
theorem quadRootComplexP_sq_sub_add_one : quadRootComplexP ^ 2 - quadRootComplexP + 1 = 0 := by
  have hsqrt : (Real.sqrt 3 : ℂ) ^ 2 = 3 := mod_cast Real.sq_sqrt (by norm_num)
  simp only [quadRootComplexP]
  linear_combination ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_sq + (-1 / 4) * hsqrt
/-- Complex sharpness witness showing `p ^ 2 - p + 1 ≠ 0` is necessary in Corollary
`\ref{construct1}` (`q-pre-Lie_algebras-11-13-Final-1.tex`, Section 2.3, L955–961) and
Proposition `\ref{qpretoqnov}` (L840–842). -/
theorem quadRootCounterMul_complex_sharpness :
    IsQNovikov (1 - quadRootComplexP) (quadRootCounterMul quadRootComplexP) ∧ ¬ IsLieAdmissible
      (pLaurentBracket quadRootComplexP (quadRootCounterMul quadRootComplexP)) :=
  ⟨isQNovikov_quadRootCounterMul quadRootComplexP_sq_sub_add_one,
    not_isLieAdmissible_pLaurentBracket_quadRootCounterMul (by norm_num) (by norm_num)
      quadRootComplexP_sq_sub_add_one⟩

end SharpnessWitnessesLaurent

section AdmissiblePairCore
variable {k A : Type*} [CommRing k] [NonUnitalCommRing A] [Module k A]

/-- Definition of an admissible pair `(P, Q)` (`\cite{LB}`, L984–987). -/
def IsAdmissiblePair (P Q : A →ₗ[k] A) : Prop := ∀ a b : A, Q (a * b) = Q a * b + a * P b
/-- Definitional unfolding of `IsAdmissiblePair`. -/
theorem isAdmissiblePair_def (P Q : A →ₗ[k] A) :
    IsAdmissiblePair P Q ↔ ∀ a b : A, Q (a * b) = Q a * b + a * P b := Iff.rfl
/-- Evaluation characterization of `IsAdmissiblePair`. -/
@[simp] theorem isAdmissiblePair_iff (P Q : A →ₗ[k] A) :
    IsAdmissiblePair P Q ↔ ∀ a b : A, Q (a * b) = Q a * b + a * P b := Iff.rfl
private lemma admissiblePair_apply_mul_comm {P Q : A →ₗ[k] A} (hPQ : IsAdmissiblePair P Q)
    (a b : A) : Q (Q a * b) = Q b * Q a + b * P (Q a) := by rw [mul_comm, hPQ]

variable [IsScalarTower k A A] [SMulCommClass k A A]

/-- Multiplication `a ∘ b := a * Q b + p • (Q a * b)` from Proposition `\ref{construct2}`. -/
def admissiblePairMul (p : k) (Q : A →ₗ[k] A) : A →ₗ[k] A →ₗ[k] A :=
  pAlgebraMul p ((LinearMap.mul k A).compl₁₂ LinearMap.id Q)
/-- Definitional unfolding of `admissiblePairMul`. -/
theorem admissiblePairMul_def (p : k) (Q : A →ₗ[k] A) :
    admissiblePairMul p Q = pAlgebraMul p ((LinearMap.mul k A).compl₁₂ LinearMap.id Q) := by
  unfold admissiblePairMul; rfl
/-- Evaluation formula for `admissiblePairMul` (Proposition `\ref{construct2}`). -/
@[simp] theorem admissiblePairMul_apply (p : k) (Q : A →ₗ[k] A) (a b : A) :
    admissiblePairMul p Q a b = a * Q b + p • (Q a * b) := by
  rw [admissiblePairMul_def, pAlgebraMul_apply]; simp [mul_comm b (Q a)]
/-- At `p = 0`, an admissible pair `(P, Q)` produces a `1`-Novikov algebra `a * Q b`. -/
theorem isQNovikov_zero_admissiblePairMul [Nontrivial k] {P Q : A →ₗ[k] A}
    (hPQ : IsAdmissiblePair P Q) :
    IsQNovikov (1 : k) (admissiblePairMul (0 : k) Q) := by
  rw [isQNovikov_one_iff, isLeftSymmetric_iff]
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩ <;>
    simp only [admissiblePairMul_apply, zero_smul, add_zero]
  · rw [hPQ b (Q c), hPQ a (Q c)]
    simp only [mul_add, mul_assoc]
    rw [mul_left_comm a b (P (Q c))]
    abel
  · exact mul_right_comm a (Q b) (Q c)
/-- Proposition `\ref{construct2}` (L988–1008): for `p ≠ 1`, `admissiblePairMul p Q` is
`(1 - p)`-Novikov (holding even without `p ≠ 0, -1`). -/
theorem isQNovikov_admissiblePairMul {P Q : A →ₗ[k] A} (hPQ : IsAdmissiblePair P Q)
    (p : k) (hp1 : p ≠ 1) : IsQNovikov (1 - p) (admissiblePairMul p Q) := by
  have : Nontrivial k := nontrivial_of_ne p 1 hp1
  rw [show admissiblePairMul p Q = pAlgebraMul p (admissiblePairMul (0 : k) Q) by
    ext a b; simp [mul_comm (Q a) b]]
  exact isQNovikov_pAlgebraMul (isQNovikov_zero_admissiblePairMul hPQ) p hp1
/-- Commutator formulas in Proposition `\ref{construct2}` (L993–996). -/
theorem commBracket_admissiblePairMul {P Q : A →ₗ[k] A} (hPQ : IsAdmissiblePair P Q) (p : k)
    (a b : A) :
    commBracket (admissiblePairMul p Q) a b = (1 - p) • (a * Q b - Q a * b) ∧
      commBracket (admissiblePairMul p Q) a b = (1 - p) • (a * P b - P a * b) := by
  have hQ : commBracket (admissiblePairMul p Q) a b = (1 - p) • (a * Q b - Q a * b) := by
    simp only [commBracket_apply, admissiblePairMul_apply, sub_smul, one_smul, smul_sub]
    rw [mul_comm b (Q a), mul_comm (Q b) a]
    abel
  have hPQsym : Q a * b + a * P b = a * Q b + P a * b := by
    rw [← hPQ a b, mul_comm a b, hPQ b a, mul_comm (Q b) a, mul_comm b (P a)]
  have hQP : a * Q b - Q a * b = a * P b - P a * b :=
    sub_eq_sub_iff_add_eq_add.mpr (hPQsym.symm.trans (add_comm _ _))
  exact ⟨hQ, hQ.trans (congrArg ((1 - p) • ·) hQP)⟩
/-- Remark (L1041–1043): every admissible pair `(P, Q)` with `p ≠ 1` yields a `(1 - p)`-pre-Lie
algebra (holding directly without `p ≠ 0, -1` or `p ^ 2 - p + 1 ≠ 0`). -/
theorem isQPreLie_admissiblePairMul {P Q : A →ₗ[k] A} (hPQ : IsAdmissiblePair P Q)
    (p : k) (hp1 : p ≠ 1) : IsQPreLie (1 - p) (admissiblePairMul p Q) := by
  refine (isQPreLie_iff _ _).mpr ⟨sub_ne_zero.mpr hp1.symm,
    (isQNovikov_admissiblePairMul hPQ p hp1).eq_one, fun a b c ↦ ?_⟩
  simp only [fun x y ↦ (commBracket_admissiblePairMul hPQ p x y).1, map_smul,
    LinearMap.smul_apply, map_sub, LinearMap.sub_apply, admissiblePairMul_apply]
  rw [admissiblePair_apply_mul_comm hPQ, admissiblePair_apply_mul_comm hPQ,
    admissiblePair_apply_mul_comm hPQ, hPQ, hPQ, hPQ]
  simp only [add_mul]
  have hq : ∀ x y z : A, (Q x * y) * Q z = (y * Q z) * Q x := fun x y z ↦ by
    rw [mul_comm (Q x) y, mul_assoc, mul_comm (Q x) (Q z), ← mul_assoc]
  have hpq : ∀ x y z : A, (z * P (Q y)) * x = (x * P (Q y)) * z := fun x y z ↦ by
    rw [mul_right_comm z, mul_comm z x, ← mul_right_comm x]
  rw [mul_comm (Q b) (Q a), mul_comm (Q c) (Q b), mul_comm (Q a) (Q c),
    hq a b c, hq b c a, hq c a b, hpq a b c, hpq b c a, hpq c a b]
  module

end AdmissiblePairCore

/-- Example (L1011–1017): `(P, P + c • L_lam)` is an admissible pair on `A` for any `c : k`. -/
theorem isAdmissiblePair_derivation_add_mulLeft {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (c : k) (lam : A) (P : Derivation k A A) :
    IsAdmissiblePair P.toLinearMap (P.toLinearMap + c • LinearMap.mulLeft k lam) := by
  intro a b; simp [P.leibniz, Algebra.smul_def]; ring
/-- Example (L1011–1017): `admissiblePairMul p (P + (p + 1)⁻¹ • L_lam)` is
`derivationEltMul`. -/
theorem admissiblePairMul_derivation_add_mulLeft {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] {p : k} (hp_neg : p ≠ -1) (lam : A) (P : Derivation k A A) :
    admissiblePairMul p (P.toLinearMap + (p + 1)⁻¹ • LinearMap.mulLeft k lam) =
      derivationEltMul (1 - p) lam P := by
  have hp1 : p + 1 ≠ 0 := fun h ↦ hp_neg (eq_neg_of_add_eq_zero_left h)
  ext a b; simp only [admissiblePairMul_apply, derivationEltMul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply, sub_sub_cancel]
  simp only [Algebra.smul_def]
  have halg : algebraMap k A ((p + 1)⁻¹ + p * (p + 1)⁻¹) = 1 := by
    rw [show (p + 1)⁻¹ + p * (p + 1)⁻¹ = 1 by field_simp [hp1]; ring, map_one]
  rw [map_add, map_mul] at halg; linear_combination (a * (lam * b)) * halg
/-- Example (L1011–1017): for `p ≠ 1, -1`, `derivationEltMul (1 - p) lam P` is
`(1 - p)`-Novikov. -/
theorem isQNovikov_derivationEltMul_one_sub {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] {p : k} (hp1 : p ≠ 1) (hp_neg : p ≠ -1) (lam : A) (P : Derivation k A A) :
    IsQNovikov (1 - p) (derivationEltMul (1 - p) lam P) := by
  rw [← admissiblePairMul_derivation_add_mulLeft hp_neg lam P]
  exact isQNovikov_admissiblePairMul
    (isAdmissiblePair_derivation_add_mulLeft (p + 1)⁻¹ lam P) p hp1
/-- Example (L1011–1017, scalar): `(P, P + c • id)` is an admissible pair on `A`. -/
theorem isAdmissiblePair_derivation_add_smul_id {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (c : k) (P : Derivation k A A) :
    IsAdmissiblePair P.toLinearMap (P.toLinearMap + c • LinearMap.id) := by
  intro a b; simp [P.leibniz, Algebra.smul_def]; ring
/-- Example (L1011–1017): `derivationScalarMul (1 - p) lam P` is `(1 - p)`-Novikov
(`p ≠ 1, -1`). -/
theorem isQNovikov_derivationScalarMul_one_sub {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] {p : k} (hp1 : p ≠ 1) (hp_neg : p ≠ -1) (lam : k) (P : Derivation k A A) :
    IsQNovikov (1 - p) (derivationScalarMul (1 - p) lam P) := by
  rw [show derivationScalarMul (1 - p) lam P =
      derivationEltMul (1 - p) (algebraMap k A lam) P by
    ext a b; simp [Algebra.smul_def, mul_assoc]]
  exact isQNovikov_derivationEltMul_one_sub hp1 hp_neg (algebraMap k A lam) P

section TensorCore
variable {k A V : Type*} [CommRing k] [NonUnitalCommRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup V] [Module k V]

/-- Tensor-product bracket (Proposition L1018–1038) on `A ⊗[k] V`. -/
noncomputable def admissiblePairTensorBracket (p : k) (Q : A →ₗ[k] A)
    (mulV : V →ₗ[k] V →ₗ[k] V) : (A ⊗[k] V) →ₗ[k] (A ⊗[k] V) →ₗ[k] (A ⊗[k] V) :=
  let leftQ := (LinearMap.mul k A).compl₁₂ Q LinearMap.id
  let rightQ := (LinearMap.mul k A).compl₁₂ LinearMap.id Q
  TensorProduct.map₂ (leftQ + p • rightQ) mulV -
    TensorProduct.map₂ (rightQ + p • leftQ) mulV.flip
/-- Definitional unfolding of `admissiblePairTensorBracket`. -/
theorem admissiblePairTensorBracket_def (p : k) (Q : A →ₗ[k] A) (mulV : V →ₗ[k] V →ₗ[k] V) :
    admissiblePairTensorBracket p Q mulV =
      TensorProduct.map₂ ((LinearMap.mul k A).compl₁₂ Q LinearMap.id +
          p • (LinearMap.mul k A).compl₁₂ LinearMap.id Q) mulV -
        TensorProduct.map₂ ((LinearMap.mul k A).compl₁₂ LinearMap.id Q +
          p • (LinearMap.mul k A).compl₁₂ Q LinearMap.id) mulV.flip := by
  unfold admissiblePairTensorBracket; rfl
/-- Evaluation of `admissiblePairTensorBracket` on pure tensors `a ⊗ₜ u` and `b ⊗ₜ v`. -/
@[simp] theorem admissiblePairTensorBracket_tmul (p : k) (Q : A →ₗ[k] A)
    (mulV : V →ₗ[k] V →ₗ[k] V) (a b : A) (u v : V) :
    admissiblePairTensorBracket p Q mulV (a ⊗ₜ[k] u) (b ⊗ₜ[k] v) =
      (Q a * b + p • (a * Q b)) ⊗ₜ[k] mulV u v -
        (a * Q b + p • (Q a * b)) ⊗ₜ[k] mulV v u := by
  simp [admissiblePairTensorBracket, TensorProduct.map₂_apply_tmul]
/-- Skew-symmetry sum `[x, y] + [y, x] = 0` for `admissiblePairTensorBracket`. -/
theorem admissiblePairTensorBracket_add_swap (p : k) (Q : A →ₗ[k] A)
    (mulV : V →ₗ[k] V →ₗ[k] V) (x y : A ⊗[k] V) :
    admissiblePairTensorBracket p Q mulV x y + admissiblePairTensorBracket p Q mulV y x = 0 :=
  tmul_add_swap (admissiblePairTensorBracket p Q mulV) (fun a b u v ↦ by
    simp only [admissiblePairTensorBracket_tmul, mul_comm b (Q a), mul_comm (Q b) a]; abel) x y
/-- Alternating property `[x, x] = 0` for `admissiblePairTensorBracket`. -/
theorem admissiblePairTensorBracket_self (p : k) (Q : A →ₗ[k] A)
    (mulV : V →ₗ[k] V →ₗ[k] V) (x : A ⊗[k] V) :
    admissiblePairTensorBracket p Q mulV x x = 0 :=
  tmul_self_eq_zero (admissiblePairTensorBracket p Q mulV)
    (admissiblePairTensorBracket_add_swap p Q mulV) (fun a u ↦ by simp [mul_comm a (Q a)]) x
/-- Reduction of `admissiblePairTensorBracket` to `p = 0` via `pAlgebraMul (-p) mulV`. -/
theorem admissiblePairTensorBracket_eq_zero_pAlgebraMul (p : k) (Q : A →ₗ[k] A)
    (mulV : V →ₗ[k] V →ₗ[k] V) :
    admissiblePairTensorBracket p Q mulV =
      admissiblePairTensorBracket (0 : k) Q (pAlgebraMul (-p) mulV) := by
  apply TensorProduct.ext'; intro a u; apply TensorProduct.ext'; intro b v
  simp only [admissiblePairTensorBracket_tmul, zero_smul, add_zero, pAlgebraMul_apply,
    neg_smul, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_neg,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']; abel
private lemma jacobi_admissiblePairTensorBracket_zero_tmul {P Q : A →ₗ[k] A}
    (hPQ : IsAdmissiblePair P Q) {mulS : V →ₗ[k] V →ₗ[k] V} (hnov : IsQNovikov (1 : k) mulS)
    (a b c : A) (u v w : V) :
    cyclicSum (fun x y z ↦ admissiblePairTensorBracket (0 : k) Q mulS x
        (admissiblePairTensorBracket (0 : k) Q mulS y z))
      (a ⊗ₜ[k] u) (b ⊗ₜ[k] v) (c ⊗ₜ[k] w) = 0 := by
  have : Nontrivial k := nontrivial_of_ne 1 0 hnov.ne_zero
  obtain ⟨hls, hrc⟩ := (isQNovikov_one_iff mulS).mp hnov
  simp only [cyclicSum_apply, admissiblePairTensorBracket_tmul, zero_smul, add_zero, map_sub]
  rw [hPQ b (Q c), hPQ c (Q a), hPQ a (Q b), admissiblePair_apply_mul_comm hPQ b c,
    admissiblePair_apply_mul_comm hPQ c a, admissiblePair_apply_mul_comm hPQ a b,
    leftSymmetric_swap hls u v w, leftSymmetric_swap hls v w u, leftSymmetric_swap hls w u v,
    hrc w v u, hrc u w v, hrc v u w]
  let f1 (x y z : A) := Q x * (Q y * z) - Q y * (z * Q x)
  let f2 (x y z : A) := Q x * (Q y * z) - Q z * (Q x * y) -
    z * (Q y * Q x + y * P (Q x)) + y * (Q z * Q x + z * P (Q x))
  have h1 : ∀ x y z : A, f1 x y z = 0 := fun x y z ↦ by
    dsimp [f1]; rw [mul_comm z (Q x), mul_left_comm (Q x) (Q y) z, sub_self]
  have h2 : ∀ x y z : A, f2 x y z = 0 := fun x y z ↦ by
    dsimp [f2]; simp only [mul_add]
    rw [mul_comm z (Q y * Q x), mul_comm (Q y) (Q x), mul_assoc (Q x) (Q y) z,
      mul_comm y (Q z * Q x), mul_assoc (Q z) (Q x) y, mul_left_comm z y (P (Q x))]
    abel
  trans f1 a b c ⊗ₜ[k] mulS v (mulS u w) + f1 b c a ⊗ₜ[k] mulS w (mulS v u) +
      f1 c a b ⊗ₜ[k] mulS u (mulS w v) + f2 a b c ⊗ₜ[k] mulS (mulS u v) w +
      f2 b c a ⊗ₜ[k] mulS (mulS v w) u + f2 c a b ⊗ₜ[k] mulS (mulS w u) v
  · dsimp [f1, f2]; simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub,
      TensorProduct.add_tmul, TensorProduct.sub_tmul]; abel
  · simp [h1, h2]
/-- Base case (`p = 0`) of Proposition L1018–1038 (`\cite[Proposition 3.33]{LB}`). -/
theorem isLieBracket_admissiblePairTensorBracket_zero {P Q : A →ₗ[k] A}
    (hPQ : IsAdmissiblePair P Q) {mulS : V →ₗ[k] V →ₗ[k] V} (hnov : IsQNovikov (1 : k) mulS) :
    IsLieBracket (admissiblePairTensorBracket (0 : k) Q mulS) :=
  ⟨admissiblePairTensorBracket_self (0 : k) Q mulS,
    isLieBracket_jacobi_of_tmul (admissiblePairTensorBracket (0 : k) Q mulS)
      (jacobi_admissiblePairTensorBracket_zero_tmul hPQ hnov)⟩

end TensorCore

/-- Proposition (L1018–1038, `p ≠ 0, 1`, `p ^ 2 - p + 1 ≠ 0`): Lie bracket on `A ⊗[F] V`
(holding even without `p ≠ -1`). -/
theorem isLieBracket_admissiblePairTensorBracket {F A V : Type*} [Field F]
    [NonUnitalCommRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [AddCommGroup V] [Module F V] {p : F} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hp2 : p ^ 2 - p + 1 ≠ 0) {P Q : A →ₗ[F] A} (hPQ : IsAdmissiblePair P Q)
    {mulV : V →ₗ[F] V →ₗ[F] V} (hnov : IsQNovikov (1 - p) mulV) :
    IsLieBracket (admissiblePairTensorBracket p Q mulV) := by
  have h1p2 : (1 - p) ^ 2 - (1 - p) + 1 ≠ 0 := by
    rwa [show (1 - p : F) ^ 2 - (1 - p) + 1 = p ^ 2 - p + 1 by ring]
  rw [admissiblePairTensorBracket_eq_zero_pAlgebraMul]
  exact isLieBracket_admissiblePairTensorBracket_zero hPQ
    (isQNovikov_one_pAlgebraMul_neg hp0 hp1 (isQPreLie_of_isQNovikov h1p2 hnov) hnov)
/-- Proposition (L1018–1038) stated via `IsLieAdmissible`. -/
theorem isLieAdmissible_admissiblePairTensorBracket {F A V : Type*} [Field F]
    [NonUnitalCommRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    [AddCommGroup V] [Module F V] {p : F} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    (hp2 : p ^ 2 - p + 1 ≠ 0) {P Q : A →ₗ[F] A} (hPQ : IsAdmissiblePair P Q)
    {mulV : V →ₗ[F] V →ₗ[F] V} (hnov : IsQNovikov (1 - p) mulV) :
    IsLieAdmissible (admissiblePairTensorBracket p Q mulV) :=
  isLieBracket_isLieAdmissible (isLieBracket_admissiblePairTensorBracket hp0 hp1 hp2 hPQ hnov)
/-- `(Polynomial.derivative, Polynomial.derivative)` is an admissible pair on `Polynomial k`. -/
theorem isAdmissiblePair_polynomial_derivative {k : Type*} [CommRing k] :
    IsAdmissiblePair (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k)
      Polynomial.derivative := fun _ _ ↦ Polynomial.derivative_mul
private noncomputable def extractPolyCoeff {k V : Type*} [CommRing k] [AddCommGroup V]
    [Module k V] (n : ℕ) : (Polynomial k ⊗[k] V) →ₗ[k] V :=
  TensorProduct.lift ((LinearMap.lsmul k V).comp (Polynomial.lcoeff k n))
private lemma extractPolyCoeff_tmul {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (n : ℕ) (f : Polynomial k) (v : V) :
    extractPolyCoeff n (f ⊗ₜ[k] v) = f.coeff n • v := by simp [extractPolyCoeff]
private lemma poly_coeff_smul {k : Type*} [CommRing k] (r : k) (f : Polynomial k) (n : ℕ) :
    (r • f).coeff n = r * f.coeff n := by simp [Polynomial.smul_eq_C_mul]
/-- Sharpness witness (`p ^ 2 - p + 1 = 0`) for Proposition (L1018–1038) on
`Polynomial k ⊗[k] (Fin 7 → k)` (`IsLieAdmissible` negation). -/
theorem not_isLieAdmissible_admissiblePairTensorBracket_quadRootCounterMul {k : Type*}
    [CommRing k] [IsDomain k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {p : k}
    (hp2 : p ^ 2 - p + 1 = 0) :
    ¬ IsLieAdmissible (admissiblePairTensorBracket p
      (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) (quadRootCounterMul p)) := by
  intro hadm; let e (j : Fin 7) : Fin 7 → k := fun i ↦ if i = j then 1 else 0
  let D := (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k)
  have h4 := four_smul_cyclicSum_eq_zero_of_isLieAdmissible
    (admissiblePairTensorBracket_self p D (quadRootCounterMul p)) hadm
    ((1 : Polynomial k) ⊗ₜ[k] e 0) (Polynomial.X ⊗ₜ[k] e 1) ((Polynomial.X ^ 2) ⊗ₜ[k] e 2)
  have hcoord := congrFun (congrArg (extractPolyCoeff 1) h4) 6
  have hderiv : Polynomial.derivative (Polynomial.X ^ 2 : Polynomial k) =
      (2 : k) • Polynomial.X := by simp [two_smul, add_mul]
  simp only [D, e, cyclicSum_apply, admissiblePairTensorBracket_tmul, Polynomial.derivative_one,
    Polynomial.derivative_X, hderiv, zero_mul, mul_zero, one_mul, mul_one, smul_zero, add_zero,
    zero_add, map_sub, map_add, map_smul, extractPolyCoeff_tmul, Polynomial.coeff_X,
    Polynomial.coeff_add, Polynomial.coeff_X_mul, poly_coeff_smul, Polynomial.coeff_one,
    smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    quadRootCounterMul_apply, map_zero] at hcoord
  norm_num at hcoord
  exact quadRoot_sharpness_absurd h2 h3 hp2
    (hcoord.imp id fun hc ↦ by linear_combination hc - (2 * p + 10) * hp2)
/-- Sharpness witness (`p ^ 2 - p + 1 = 0`) for Proposition (L1018–1038, `IsLieBracket`
negation). -/
theorem not_isLieBracket_admissiblePairTensorBracket_quadRootCounterMul {k : Type*} [CommRing k]
    [IsDomain k] (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) {p : k} (hp2 : p ^ 2 - p + 1 = 0) :
    ¬ IsLieBracket (admissiblePairTensorBracket p
      (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) (quadRootCounterMul p)) :=
  fun hbr ↦ not_isLieAdmissible_admissiblePairTensorBracket_quadRootCounterMul h2 h3 hp2
    (isLieBracket_isLieAdmissible hbr)
/-- Complex sharpness witness showing `p ^ 2 - p + 1 ≠ 0` is necessary in Proposition
(L1018–1038, `q-pre-Lie_algebras-11-13-Final-1.tex`, Section 2.3). -/
theorem admissiblePairTensorBracket_complex_sharpness :
    IsAdmissiblePair (Polynomial.derivative : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ)
        Polynomial.derivative ∧
      IsQNovikov (1 - quadRootComplexP) (quadRootCounterMul quadRootComplexP) ∧
      ¬ IsLieAdmissible (admissiblePairTensorBracket quadRootComplexP
        Polynomial.derivative (quadRootCounterMul quadRootComplexP)) :=
  ⟨isAdmissiblePair_polynomial_derivative,
    isQNovikov_quadRootCounterMul quadRootComplexP_sq_sub_add_one,
    not_isLieAdmissible_admissiblePairTensorBracket_quadRootCounterMul (by norm_num) (by norm_num)
      quadRootComplexP_sq_sub_add_one⟩

/-- Non-unital witness: `AdmissiblePairCore` and `TensorCore` apply to the non-unital
commutative associative `ℚ`-algebra `X * ℚ[X]` (`1 ∉ S`, `P f := X * f'`, `P ≠ 0`). -/
theorem nonUnital_admissiblePair_witness :
    ∃ (S : NonUnitalSubalgebra ℚ (Polynomial ℚ)) (P : S →ₗ[ℚ] S),
      (1 : Polynomial ℚ) ∉ S ∧ P ≠ 0 ∧ IsAdmissiblePair P P ∧
        IsQNovikov (1 - (2 : ℚ)) (admissiblePairMul (2 : ℚ) P) ∧
        IsQPreLie (1 - (2 : ℚ)) (admissiblePairMul (2 : ℚ) P) ∧
        IsLieBracket (admissiblePairTensorBracket (2 : ℚ) P (LinearMap.mul ℚ ℚ)) := by
  let S : NonUnitalSubalgebra ℚ (Polynomial ℚ) :=
    NonUnitalAlgebra.adjoin ℚ ({Polynomial.X} : Set (Polynomial ℚ))
  have hXmem : Polynomial.X ∈ S := NonUnitalAlgebra.self_mem_adjoin_singleton ℚ Polynomial.X
  have hXmul : ∀ g : Polynomial ℚ, Polynomial.X * g ∈ S := fun g ↦ by
    induction g using Polynomial.induction_on' with
    | add _ _ hp hq => rw [mul_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, mul_smul_comm]
      refine S.smul_mem a ?_
      induction n with
      | zero => simpa using hXmem
      | succ m ih => rw [pow_succ, ← mul_assoc]; exact S.mul_mem ih hXmem
  let P : S →ₗ[ℚ] S :=
    { toFun := fun f ↦ ⟨Polynomial.X * Polynomial.derivative f.1, hXmul _⟩
      map_add' := fun f g ↦ Subtype.ext <| by simp [mul_add]
      map_smul' := fun r f ↦ Subtype.ext <| by simp }
  have h1not : (1 : Polynomial ℚ) ∉ S := fun h1 ↦ by
    have heval : ∀ f ∈ S, Polynomial.eval 0 f = 0 := fun f hf ↦ by
      induction hf using NonUnitalAlgebra.adjoin_induction with
      | mem x hx => rcases Set.mem_singleton_iff.mp hx with rfl; simp
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx => simp [Polynomial.eval_smul, hx]
      | mul x y _ _ hx hy => simp [hx, hy]
    simpa using heval 1 h1
  have hPne : P ≠ 0 := fun h ↦ by
    have h0 := congrArg Subtype.val (LinearMap.congr_fun h ⟨Polynomial.X, hXmem⟩)
    simp [P] at h0
  have hPQ : IsAdmissiblePair P P := fun f g ↦ Subtype.ext <| by
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, NonUnitalSubalgebra.coe_add,
      NonUnitalSubalgebra.coe_mul, Polynomial.derivative_mul]
    ring
  have hnovQ : IsQNovikov (1 - (2 : ℚ)) (LinearMap.mul ℚ ℚ) := by
    refine (isQNovikov_iff _ _).mpr ⟨by norm_num, fun a b c ↦ ?_, fun a b c ↦ ?_⟩ <;>
      (simp only [commBracket_apply, LinearMap.mul_apply', smul_eq_mul]; ring)
  exact ⟨S, P, h1not, hPne, hPQ, isQNovikov_admissiblePairMul hPQ 2 (by norm_num),
    isQPreLie_admissiblePairMul hPQ 2 (by norm_num),
    isLieBracket_admissiblePairTensorBracket (by norm_num) (by norm_num) (by norm_num) hPQ hnovQ⟩

end Papers.arxiv_2607_08389
