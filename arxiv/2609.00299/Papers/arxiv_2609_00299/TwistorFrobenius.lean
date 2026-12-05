module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.GlobalCurve
public import Papers.arxiv_2609_00299.TwistorEquivariance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd Monoid Action on the Twistor Line and Ramification at $2$

Formalizes Section 7.2 (`CC.tex:1151-1195`, Proposition ) of Alain
Connes and Caterina Consani, *The Absolute Twistor Line and the Geometry of
$\overline{\mathrm{Spec}\,\mathbf{Z}}$*:

1. Algebraic Frobenius action `frobXF12Points` of `OddNatPos` on `XF12Points K` defined directly
   by precomposition with `bombelliFrobenius` on the affine charts $\Omega_\pm(K)$ and glued via
   `bombelliFrobenius_comm_xRhoPlus` and `bombelliFrobenius_comm_xRhoMinus`.
2. Chart evaluations modulo $4$ ($J^n = (-1)^{(n-1)/2} J$) and algebraic commutation with
   `alphaXF12Points` and Galois post-composition `ringHomXF12Points` / `conjXF12Points`.
3. Descended action `frobCInftyPoints` on $\mathscr{C}_\infty(K)$ and Proposition
    (`cInftyComplexEquiv_frobCInftyPoints`): under
   $\mathscr{C}_\infty(\mathbb{C}) \simeq \widehat{\mathbb{C}}$, `frobCInftyPoints n` agrees
   strictly with `oddFrobTwistorMap n` ($z \mapsto z^n$ for $n \equiv 1 \pmod 4$,
   $z \mapsto -1/z^n$ for $n \equiv 3 \pmod 4$) and commutes with complex conjugation / the
   twistor real structure (`frobCInftyPoints_conjCInftyPoints`).
4. Interaction with $\Omega_{\mathrm{spatial}}(\mathbb{C}) \cong \mathbb{C}^\times$
   (`frobCInftyPoints_omegaSmul_of_mod_one`, `frobCInftyPoints_omegaSmul_of_mod_three`) and the
   even-exponent ramification-at-$2$ obstruction on `xAlgPlus`, `xAlgMinus`, `xAlgGeneric`, and
   `xAlgTop`.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`, Section 7.2):
- : `frobXF12Points`, `frobXF12Points_alphaXF12Points`,
  `frobCInftyPoints`, `instMulActionOddNatPosCInftyPoints`, `frobCInftyPoints_conjCInftyPoints`,
  `cInftyComplexEquiv_frobCInftyPoints`, `cInftyComplexEquiv_frobCInftyPoints_of_mod_one`,
  `cInftyComplexEquiv_frobCInftyPoints_of_mod_three`, `cInftyComplexEquivCP1_frobCInftyPoints`.
- Section 7.2 ramification at $2$ & Section 6 bridge: `frobCInftyPoints_omegaSmul_of_mod_one`,
  `frobCInftyPoints_omegaSmul_of_mod_three`, `not_exists_even_pow_xAlgPlus_endomorphism`,
  `not_exists_even_pow_xAlgMinus_endomorphism`, `not_exists_even_pow_xAlgGeneric_endomorphism`,
  `not_exists_even_pow_xAlgTop_endomorphism`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory SegalGammaSet
open scoped OnePoint Papers.arxiv_2609_00299

universe u

/-! ### 1. Algebraic Frobenius action on $\mathcal{X}(K)$ via `bombelliFrobenius` -/

private lemma bombelliGenM_eq_homEquiv_fst {M : Type u} [CommMonoidWithZero M]
    {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ : bombelliAlg M ⟶ A) (m : M) :
    φ.toHom.toObj1Hom (bombelliGenM m) = (bombelliHomEquiv M A φ).1 m :=
  SAlgebra.Obj1.ext (by
    rw [bombelliHomEquiv_apply_fst, SAlgebra.Hom.toObj1Hom_apply, bombelliGenM_val])

private lemma bombelliFrobenius_comp_homEquiv {M : Type u} [CommMonoidWithZero M] (n : ℕ)
    (hn : Odd n) {A : CommSAlgebraOver spmSAlgebraU.{u}} (φ : bombelliAlg M ⟶ A) :
    let _ := SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
    (∀ m : M, (bombelliHomEquiv M A (bombelliFrobenius M n hn ≫ φ)).1 m =
      (bombelliHomEquiv M A φ).1 m ^ n) ∧
    ((bombelliHomEquiv M A (bombelliFrobenius M n hn ≫ φ)).2.1 =
      (bombelliHomEquiv M A φ).2.1 ^ n) := by
  let _ := SAlgebra.commMonoidWithZeroObj1 A.toSAlgebra A.isComm
  constructor
  · intro m
    rw [← bombelliGenM_eq_homEquiv_fst]
    change φ.toHom.toObj1Hom ((bombelliFrobenius M n hn).toHom.toObj1Hom (bombelliGenM m)) = _
    rw [bombelliFrobenius_genM, bombelliGenM_pow, map_pow, bombelliGenM_eq_homEquiv_fst]
  · rw [bombelliHomEquiv_apply_snd]
    change φ.toHom.toObj1Hom ((bombelliFrobenius M n hn).toHom.toObj1Hom (bombelliGenJ M)) = _
    rw [bombelliFrobenius_genJ, map_pow, ← bombelliHomEquiv_apply_snd]

private lemma bombelliFrobenius_coe_one (M : Type u) [CommMonoidWithZero M] :
    bombelliFrobenius M (1 : OddNatPos).1 (mem_oddNatPosSubmonoid_iff.1 (1 : OddNatPos).2) =
      𝟙 (bombelliAlg M) := by
  have h : ∀ (n : ℕ) (hn : Odd n), n = 1 → bombelliFrobenius M n hn = 𝟙 (bombelliAlg M) := by
    rintro n hn rfl; exact bombelliFrobenius_one M
  exact h _ _ (Submonoid.coe_one _)

private lemma bombelliFrobenius_coe_mul (M : Type u) [CommMonoidWithZero M] (m n : OddNatPos) :
    bombelliFrobenius M (m * n).1 (mem_oddNatPosSubmonoid_iff.1 (m * n).2) =
      bombelliFrobenius M m.1 (mem_oddNatPosSubmonoid_iff.1 m.2) ≫
        bombelliFrobenius M n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) := by
  have h : ∀ (a b c : ℕ) (ha : Odd a) (hb : Odd b) (hc : Odd c), c = a * b →
      bombelliFrobenius M c hc = bombelliFrobenius M a ha ≫ bombelliFrobenius M b hb := by
    rintro a b c ha hb hc rfl; exact bombelliFrobenius_mul M ha hb
  exact h _ _ _ _ _ _ (Submonoid.coe_mul oddNatPosSubmonoid m n)

/-- Algebraic action of `n : OddNatPos` on `XF12Points K`, defined by precomposition with
`bombelliFrobenius` on the affine charts $\Omega_\pm(K)$ and glued via
`bombelliFrobenius_comm_xRhoPlus` and `bombelliFrobenius_comm_xRhoMinus`. -/
def frobXF12Points {K : Type u} [Field K] (n : OddNatPos) (p : XF12Points K) : XF12Points K :=
  let hn := mem_oddNatPosSubmonoid_iff.1 n.2
  xF12PointsLift
    (fun φ : xAlgPlus.{u} ⟶ emOverF12 K ↦
      xF12PointsInl (bombelliFrobenius ZGe0Mon.{u} n.1 hn ≫ φ))
    (fun φ : xAlgMinus.{u} ⟶ emOverF12 K ↦
      xF12PointsInr (bombelliFrobenius ZLe0Mon.{u} n.1 hn ≫ φ))
    (fun ψ ↦ by
      rw [← Category.assoc, bombelliFrobenius_comm_xRhoPlus, Category.assoc,
        xF12PointsInl_rhoPlus_eq_inr_rhoMinus, ← Category.assoc,
        ← bombelliFrobenius_comm_xRhoMinus, Category.assoc])
    p

@[simp, grind =] theorem frobXF12Points_inl {K : Type u} [Field K] (n : OddNatPos)
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    frobXF12Points n (xF12PointsInl φ) =
      xF12PointsInl (bombelliFrobenius ZGe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ) :=
  xF12PointsLift_inl _ _ _ φ

@[simp, grind =] theorem frobXF12Points_inr {K : Type u} [Field K] (n : OddNatPos)
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    frobXF12Points n (xF12PointsInr φ) =
      xF12PointsInr (bombelliFrobenius ZLe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ) :=
  xF12PointsLift_inr _ _ _ φ

@[simp, grind =] theorem frobXF12Points_one {K : Type u} [Field K] (p : XF12Points K) :
    frobXF12Points 1 p = p := by
  induction p using xF12Points_ind with
  | hInl φ => rw [frobXF12Points_inl, bombelliFrobenius_coe_one ZGe0Mon.{u}, Category.id_comp]
  | hInr φ => rw [frobXF12Points_inr, bombelliFrobenius_coe_one ZLe0Mon.{u}, Category.id_comp]

/-- Multiplicativity of `frobXF12Points` under `OddNatPos`. -/
theorem frobXF12Points_mul {K : Type u} [Field K] (m n : OddNatPos) (p : XF12Points K) :
    frobXF12Points (m * n) p = frobXF12Points m (frobXF12Points n p) := by
  induction p using xF12Points_ind with
  | hInl φ =>
    rw [frobXF12Points_inl, frobXF12Points_inl, frobXF12Points_inl,
      bombelliFrobenius_coe_mul ZGe0Mon.{u} m n, Category.assoc]
  | hInr φ =>
    rw [frobXF12Points_inr, frobXF12Points_inr, frobXF12Points_inr,
      bombelliFrobenius_coe_mul ZLe0Mon.{u} m n, Category.assoc]

/-- Scoped monoid action of `OddNatPos` on `XF12Points K`. -/
scoped instance instMulActionOddNatPosXF12Points (K : Type u) [Field K] :
    MulAction OddNatPos (XF12Points K) where
  smul := frobXF12Points
  one_smul := frobXF12Points_one
  mul_smul := frobXF12Points_mul

@[simp] theorem oddNatPos_smul_xF12Points_def {K : Type u} [Field K] (n : OddNatPos)
    (p : XF12Points K) : n • p = frobXF12Points n p := by rfl

/-! ### 2. Chart evaluations modulo $4$ and algebraic symmetries -/

/-- If $j^2 = -1$ and $n$ is odd, then $j^n = (-1)^{(n-1)/2} j$ (`CC.tex:1174`). -/
theorem sqrt_neg_one_pow_odd {K : Type u} [CommRing K] {j : K} (hj : j ^ 2 = -1)
    {n : ℕ} (hn : Odd n) : j ^ n = (-1 : K) ^ ((n - 1) / 2) * j := by
  obtain ⟨k, rfl⟩ := hn
  rw [pow_add, pow_one, pow_mul, hj, show (2 * k + 1 - 1) / 2 = k by omega]

/-- If $j^2 = -1$ and $n \equiv 1 \pmod 4$, then $j^n = j$. -/
theorem sqrt_neg_one_pow_mod_four_eq_one {K : Type u} [CommRing K] {j : K} (hj : j ^ 2 = -1)
    {n : ℕ} (hn : n % 4 = 1) : j ^ n = j := by
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  rw [sqrt_neg_one_pow_odd hj hodd]
  have heven : Even ((n - 1) / 2) := by rw [Nat.even_iff]; omega
  rw [heven.neg_one_pow, one_mul]

/-- If $j^2 = -1$ and $n \equiv 3 \pmod 4$, then $j^n = -j$. -/
theorem sqrt_neg_one_pow_mod_four_eq_three {K : Type u} [CommRing K] {j : K} (hj : j ^ 2 = -1)
    {n : ℕ} (hn : n % 4 = 3) : j ^ n = -j := by
  have hodd : Odd n := by rw [Nat.odd_iff]; omega
  rw [sqrt_neg_one_pow_odd hj hodd]
  have hodd2 : Odd ((n - 1) / 2) := by rw [Nat.odd_iff]; omega
  rw [hodd2.neg_one_pow, neg_one_mul]

@[simp, grind =] theorem xPlusPointsEquiv_comp_frob {K : Type u} [Field K] (n : OddNatPos)
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    xPlusPointsEquiv K
        (bombelliFrobenius ZGe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ) =
      ((xPlusPointsEquiv K φ).1 ^ n.1,
        ⟨(xPlusPointsEquiv K φ).2.1 ^ n.1, by
          rw [← pow_mul, mul_comm, pow_mul, (xPlusPointsEquiv K φ).2.2,
            (mem_oddNatPosSubmonoid_iff.1 n.2).neg_one_pow]⟩) := by
  have h := bombelliFrobenius_comp_homEquiv n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) φ
  refine Prod.ext ?_ (Subtype.ext ?_)
  · dsimp only
    rw [xPlusPointsEquiv_apply_fst, xPlusPointsEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
      bombelliEmHomEquiv_apply_fst]
    exact congrArg (emObj1Equiv K) (h.1 coordTPlus.{u}) |>.trans (map_pow (emObj1Equiv K) _ _)
  · dsimp only
    rw [xPlusPointsEquiv_apply_snd, xPlusPointsEquiv_apply_snd, bombelliEmHomEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd]
    exact congrArg (emObj1Equiv K) h.2 |>.trans (map_pow (emObj1Equiv K) _ _)

@[simp, grind =] theorem xMinusPointsEquiv_comp_frob {K : Type u} [Field K] (n : OddNatPos)
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    xMinusPointsEquiv K
        (bombelliFrobenius ZLe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ) =
      ((xMinusPointsEquiv K φ).1 ^ n.1,
        ⟨(xMinusPointsEquiv K φ).2.1 ^ n.1, by
          rw [← pow_mul, mul_comm, pow_mul, (xMinusPointsEquiv K φ).2.2,
            (mem_oddNatPosSubmonoid_iff.1 n.2).neg_one_pow]⟩) := by
  have h := bombelliFrobenius_comp_homEquiv n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) φ
  refine Prod.ext ?_ (Subtype.ext ?_)
  · dsimp only
    rw [xMinusPointsEquiv_apply_fst, xMinusPointsEquiv_apply_fst, bombelliEmHomEquiv_apply_fst,
      bombelliEmHomEquiv_apply_fst]
    exact congrArg (emObj1Equiv K) (h.1 coordTMinus.{u}) |>.trans (map_pow (emObj1Equiv K) _ _)
  · dsimp only
    rw [xMinusPointsEquiv_apply_snd, xMinusPointsEquiv_apply_snd, bombelliEmHomEquiv_apply_snd,
      bombelliEmHomEquiv_apply_snd]
    exact congrArg (emObj1Equiv K) h.2 |>.trans (map_pow (emObj1Equiv K) _ _)

@[grind =] theorem xPlusPointsEquiv_comp_frob_fst {K : Type u} [Field K] (n : OddNatPos)
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    (xPlusPointsEquiv K
        (bombelliFrobenius ZGe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ)).1 =
      (xPlusPointsEquiv K φ).1 ^ n.1 :=
  congrArg Prod.fst (xPlusPointsEquiv_comp_frob n φ)

@[grind =] theorem xPlusPointsEquiv_comp_frob_snd_val {K : Type u} [Field K] (n : OddNatPos)
    (φ : xAlgPlus.{u} ⟶ emOverF12 K) :
    (xPlusPointsEquiv K
        (bombelliFrobenius ZGe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ)).2.1 =
      (xPlusPointsEquiv K φ).2.1 ^ n.1 :=
  congrArg (fun p ↦ p.2.1) (xPlusPointsEquiv_comp_frob n φ)

@[grind =] theorem xMinusPointsEquiv_comp_frob_fst {K : Type u} [Field K] (n : OddNatPos)
    (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    (xMinusPointsEquiv K
        (bombelliFrobenius ZLe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ)).1 =
      (xMinusPointsEquiv K φ).1 ^ n.1 :=
  congrArg Prod.fst (xMinusPointsEquiv_comp_frob n φ)

@[grind =] theorem xMinusPointsEquiv_comp_frob_snd_val {K : Type u} [Field K]
    (n : OddNatPos) (φ : xAlgMinus.{u} ⟶ emOverF12 K) :
    (xMinusPointsEquiv K
        (bombelliFrobenius ZLe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ)).2.1 =
      (xMinusPointsEquiv K φ).2.1 ^ n.1 :=
  congrArg (fun p ↦ p.2.1) (xMinusPointsEquiv_comp_frob n φ)

private lemma onePointMap_pow_weyl_comm {K : Type u} [Field K] {k : ℕ} (hk : Odd k)
    (x : OnePoint K) :
    OnePoint.map (fun z : K ↦ z ^ k) (weylOnePoint x) =
      weylOnePoint (OnePoint.map (fun z : K ↦ z ^ k) x) := by
  have hk0 : k ≠ 0 := hk.pos.ne'
  induction x using OnePoint.rec with
  | infty => rw [weylOnePoint_infty, OnePoint.map_some, OnePoint.map_infty, weylOnePoint_infty,
    zero_pow hk0]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · rw [weylOnePoint_zero, OnePoint.map_infty, OnePoint.map_some, zero_pow hk0,
        weylOnePoint_zero]
    · have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
      rw [weylOnePoint_coe hz, OnePoint.map_some, OnePoint.map_some, weylOnePoint_coe hzk,
        hk.neg_pow, inv_pow]

/-- On `xF12PointsEquivSumOnePoint`, `frobXF12Points n` with $n \equiv 1 \pmod 4$ acts by
$z \mapsto z^n$ on each copy (`CC.tex:1173-1177`). -/
theorem frobXF12Points_eq_sumOnePoint_of_mod_one {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) {n : OddNatPos} (hn1 : n.1 % 4 = 1) (p : XF12Points K) :
    xF12PointsEquivSumOnePoint hchar iK hiK (frobXF12Points n p) =
      Sum.map (OnePoint.map fun z : K ↦ z ^ n.1) (OnePoint.map fun z : K ↦ z ^ n.1)
        (xF12PointsEquivSumOnePoint hchar iK hiK p) := by
  obtain ⟨s, rfl⟩ := (xF12PointsEquivSumOnePoint hchar iK hiK).symm.surjective p
  rw [Equiv.apply_symm_apply]
  have hsq : (-iK) ^ 2 = -1 := by simp [hiK]
  rcases s with z | z <;> induction z using OnePoint.rec with
  | infty =>
    first
    | rw [xF12PointsEquivSumOnePoint_symm_inl_infty, frobXF12Points_inr,
        xF12PointsEquivSumOnePoint_inr_neg_zero hchar iK hiK _
          (by rw [xMinusPointsEquiv_comp_frob_fst, Equiv.apply_symm_apply, zero_pow n.ne_zero])
          (by rw [xMinusPointsEquiv_comp_frob_snd_val, Equiv.apply_symm_apply];
              exact sqrt_neg_one_pow_mod_four_eq_one hsq hn1),
        Sum.map_inl, OnePoint.map_infty]
    | rw [xF12PointsEquivSumOnePoint_symm_inr_infty, frobXF12Points_inr,
        xF12PointsEquivSumOnePoint_inr_pos_zero hchar iK hiK _
          (by rw [xMinusPointsEquiv_comp_frob_fst, Equiv.apply_symm_apply, zero_pow n.ne_zero])
          (by rw [xMinusPointsEquiv_comp_frob_snd_val, Equiv.apply_symm_apply];
              exact sqrt_neg_one_pow_mod_four_eq_one hiK hn1),
        Sum.map_inr, OnePoint.map_infty]
  | coe t =>
    first
    | rw [xF12PointsEquivSumOnePoint_symm_inl_coe, frobXF12Points_inl,
        xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK _
          (by rw [xPlusPointsEquiv_comp_frob_snd_val, Equiv.apply_symm_apply];
              exact sqrt_neg_one_pow_mod_four_eq_one hiK hn1),
        xPlusPointsEquiv_comp_frob_fst, Equiv.apply_symm_apply]; rfl
    | rw [xF12PointsEquivSumOnePoint_symm_inr_coe, frobXF12Points_inl,
        xF12PointsEquivSumOnePoint_inl_neg hchar iK hiK _
          (by rw [xPlusPointsEquiv_comp_frob_snd_val, Equiv.apply_symm_apply];
              exact sqrt_neg_one_pow_mod_four_eq_one hsq hn1),
        xPlusPointsEquiv_comp_frob_fst, Equiv.apply_symm_apply]; rfl

/-- On `xF12PointsEquivSumOnePoint`, `frobXF12Points n` with $n \equiv 3 \pmod 4$ maps each copy
to the opposite copy via $z \mapsto z^n$ (`CC.tex:1173-1178`). -/
theorem frobXF12Points_eq_sumOnePoint_of_mod_three {K : Type u} [Field K] (hchar : ringChar K ≠ 2)
    (iK : K) (hiK : iK ^ 2 = -1) {n : OddNatPos} (hn3 : n.1 % 4 = 3) (p : XF12Points K) :
    xF12PointsEquivSumOnePoint hchar iK hiK (frobXF12Points n p) =
      (Sum.map (OnePoint.map fun z : K ↦ z ^ n.1) (OnePoint.map fun z : K ↦ z ^ n.1)
        (xF12PointsEquivSumOnePoint hchar iK hiK p)).swap := by
  obtain ⟨s, rfl⟩ := (xF12PointsEquivSumOnePoint hchar iK hiK).symm.surjective p
  rw [Equiv.apply_symm_apply]
  have hsq : (-iK) ^ 2 = -1 := by simp [hiK]
  rcases s with z | z <;> induction z using OnePoint.rec with
  | infty =>
    first
    | rw [xF12PointsEquivSumOnePoint_symm_inl_infty, frobXF12Points_inr,
        xF12PointsEquivSumOnePoint_inr_pos_zero hchar iK hiK _
          (by rw [xMinusPointsEquiv_comp_frob_fst, Equiv.apply_symm_apply, zero_pow n.ne_zero])
          (by rw [xMinusPointsEquiv_comp_frob_snd_val, Equiv.apply_symm_apply];
              exact (sqrt_neg_one_pow_mod_four_eq_three hsq hn3).trans (neg_neg iK)),
        Sum.map_inl, Sum.swap_inl, OnePoint.map_infty]
    | rw [xF12PointsEquivSumOnePoint_symm_inr_infty, frobXF12Points_inr,
        xF12PointsEquivSumOnePoint_inr_neg_zero hchar iK hiK _
          (by rw [xMinusPointsEquiv_comp_frob_fst, Equiv.apply_symm_apply, zero_pow n.ne_zero])
          (by rw [xMinusPointsEquiv_comp_frob_snd_val, Equiv.apply_symm_apply];
              exact sqrt_neg_one_pow_mod_four_eq_three hiK hn3),
        Sum.map_inr, Sum.swap_inr, OnePoint.map_infty]
  | coe t =>
    first
    | rw [xF12PointsEquivSumOnePoint_symm_inl_coe, frobXF12Points_inl,
        xF12PointsEquivSumOnePoint_inl_neg hchar iK hiK _
          (by rw [xPlusPointsEquiv_comp_frob_snd_val, Equiv.apply_symm_apply];
              exact sqrt_neg_one_pow_mod_four_eq_three hiK hn3),
        xPlusPointsEquiv_comp_frob_fst, Equiv.apply_symm_apply]; rfl
    | rw [xF12PointsEquivSumOnePoint_symm_inr_coe, frobXF12Points_inl,
        xF12PointsEquivSumOnePoint_inl_pos hchar iK hiK _
          (by rw [xPlusPointsEquiv_comp_frob_snd_val, Equiv.apply_symm_apply];
              exact (sqrt_neg_one_pow_mod_four_eq_three hsq hn3).trans (neg_neg iK)),
        xPlusPointsEquiv_comp_frob_fst, Equiv.apply_symm_apply]; rfl

/-- In characteristic $2$, `frobXF12Points n` acts by $z \mapsto z^n$ on `OnePoint K`. -/
theorem frobXF12Points_charTwo {K : Type u} [Field K] (hchar : ringChar K = 2) (n : OddNatPos)
    (p : XF12Points K) :
    xF12PointsEquivOnePoint_of_charTwo hchar (frobXF12Points n p) =
      OnePoint.map (fun z : K ↦ z ^ n.1) (xF12PointsEquivOnePoint_of_charTwo hchar p) := by
  classical
  induction p using xF12Points_ind with
  | hInl φ =>
    rw [frobXF12Points_inl, xF12PointsEquivOnePoint_of_charTwo_inl,
      xF12PointsEquivOnePoint_of_charTwo_inl, xPlusPointsEquiv_comp_frob_fst]; rfl
  | hInr φ =>
    rw [frobXF12Points_inr]
    by_cases h0 : (xMinusPointsEquiv K φ).1 = 0
    · have h0' : (xMinusPointsEquiv K
          (bombelliFrobenius ZLe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ)).1 = 0 := by
        rw [xMinusPointsEquiv_comp_frob_fst, h0, zero_pow n.ne_zero]
      rw [xF12PointsEquivOnePoint_of_charTwo_inr_zero hchar _ h0',
        xF12PointsEquivOnePoint_of_charTwo_inr_zero hchar _ h0, OnePoint.map_infty]
    · have h0' : (xMinusPointsEquiv K
          (bombelliFrobenius ZLe0Mon.{u} n.1 (mem_oddNatPosSubmonoid_iff.1 n.2) ≫ φ)).1 ≠ 0 := by
        rw [xMinusPointsEquiv_comp_frob_fst]; exact pow_ne_zero n.1 h0
      rw [xF12PointsEquivOnePoint_of_charTwo_inr_ne_zero hchar _ h0',
        xF12PointsEquivOnePoint_of_charTwo_inr_ne_zero hchar _ h0,
        xMinusPointsEquiv_comp_frob_fst, OnePoint.map_some, inv_pow]

/-- Algebraic commutation of `frobXF12Points` with `alphaXF12Points` when $\mathrm{char}(K) \neq 2$,
proved directly from `bombelliFrobenius_comm_alphaPlusHom` and
`bombelliFrobenius_comm_alphaMinusHom`. -/
theorem frobXF12Points_alphaXF12Points_of_char_ne_two {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (n : OddNatPos) (p : XF12Points K) :
    frobXF12Points n (alphaXF12Points p) = alphaXF12Points (frobXF12Points n p) := by
  induction p using xF12Points_ind with
  | hInl φ =>
    rw [alphaXF12Points_inl hchar, frobXF12Points_inr, frobXF12Points_inl,
      alphaXF12Points_inl hchar, ← Category.assoc, bombelliFrobenius_comm_alphaPlusHom,
      Category.assoc]
  | hInr φ =>
    rw [alphaXF12Points_inr hchar, frobXF12Points_inl, frobXF12Points_inr,
      alphaXF12Points_inr hchar, ← Category.assoc, bombelliFrobenius_comm_alphaMinusHom,
      Category.assoc]

/-- `frobXF12Points` commutes with `alphaXF12Points` over every field $K$. -/
theorem frobXF12Points_alphaXF12Points {K : Type u} [Field K] (n : OddNatPos) (p : XF12Points K) :
    frobXF12Points n (alphaXF12Points p) = alphaXF12Points (frobXF12Points n p) := by
  by_cases hchar : ringChar K = 2
  · apply (xF12PointsEquivOnePoint_of_charTwo hchar).injective
    rw [frobXF12Points_charTwo hchar, alphaXF12Points_charTwo hchar,
      alphaXF12Points_charTwo hchar, frobXF12Points_charTwo hchar,
      onePointMap_pow_weyl_comm (mem_oddNatPosSubmonoid_iff.1 n.2)]
  · exact frobXF12Points_alphaXF12Points_of_char_ne_two hchar n p

/-- `frobXF12Points` commutes with Galois post-composition `ringHomXF12Points f`. -/
theorem ringHomXF12Points_frobXF12Points {K : Type u} [Field K] (f : K →+* K) (n : OddNatPos)
    (p : XF12Points K) :
    ringHomXF12Points f (frobXF12Points n p) = frobXF12Points n (ringHomXF12Points f p) := by
  induction p using xF12Points_ind with
  | hInl φ =>
    rw [frobXF12Points_inl, ringHomXF12Points_inl, ringHomXF12Points_inl, frobXF12Points_inl,
      Category.assoc]
  | hInr φ =>
    by_cases hchar : ringChar K = 2
    · apply (xF12PointsEquivOnePoint_of_charTwo hchar).injective
      simp only [ringHomXF12Points_charTwo hchar, frobXF12Points_charTwo hchar]
      induction xF12PointsEquivOnePoint_of_charTwo hchar (xF12PointsInr φ) using OnePoint.rec with
      | infty => simp
      | coe z => simp [map_pow]
    · rw [frobXF12Points_inr, ringHomXF12Points_inr hchar, ringHomXF12Points_inr hchar,
        frobXF12Points_inr, Category.assoc]

/-- Over $\mathbb{C}$, `frobXF12Points` commutes with complex conjugation `conjXF12Points`. -/
theorem conjXF12Points_frobXF12Points (n : OddNatPos) (p : XF12Points ℂ) :
    conjXF12Points (frobXF12Points n p) = frobXF12Points n (conjXF12Points p) := by
  rw [conjXF12Points_def, conjXF12Points_def, ringHomXF12Points_frobXF12Points]

/-! ### 3. Descended $\mathbb{N}^\times_{\mathrm{odd}}$-action on $\mathscr{C}_\infty$ -/

/-- Descended odd Frobenius action on $\mathscr{C}_\infty(K) = [\mathcal{X}(K) /
\langle \alpha \rangle]$ (`CC.tex:1159-1191`). -/
def frobCInftyPoints {K : Type u} [Field K] (n : OddNatPos) :
    CInftyPoints K → CInftyPoints K :=
  Quotient.lift (fun p ↦ cInftyPointsMk (frobXF12Points n p)) fun a b hab ↦ by
    rcases (cInftySetoid_iff a b).mp hab with rfl | rfl
    exacts [rfl, by rw [frobXF12Points_alphaXF12Points, cInftyPointsMk_alpha]]

@[simp, grind =] theorem frobCInftyPoints_mk {K : Type u} [Field K] (n : OddNatPos)
    (p : XF12Points K) :
    frobCInftyPoints n (cInftyPointsMk p) = cInftyPointsMk (frobXF12Points n p) := by
  rw [cInftyPointsMk_def]; rfl

@[simp, grind =] theorem frobCInftyPoints_one {K : Type u} [Field K] (q : CInftyPoints K) :
    frobCInftyPoints 1 q = q := Quotient.inductionOn q fun p ↦ by
  rw [← cInftyPointsMk_def p, frobCInftyPoints_mk, frobXF12Points_one]

/-- Multiplicativity of `frobCInftyPoints` under `OddNatPos`. -/
theorem frobCInftyPoints_mul {K : Type u} [Field K] (m n : OddNatPos) (q : CInftyPoints K) :
    frobCInftyPoints (m * n) q = frobCInftyPoints m (frobCInftyPoints n q) :=
  Quotient.inductionOn q fun p ↦ by
    rw [← cInftyPointsMk_def p, frobCInftyPoints_mk, frobCInftyPoints_mk, frobCInftyPoints_mk,
      frobXF12Points_mul]

/-- Scoped monoid action of `OddNatPos` on $\mathscr{C}_\infty(K)$. -/
scoped instance instMulActionOddNatPosCInftyPoints (K : Type u) [Field K] :
    MulAction OddNatPos (CInftyPoints K) where
  smul := frobCInftyPoints
  one_smul := frobCInftyPoints_one
  mul_smul := frobCInftyPoints_mul

@[simp] theorem oddNatPos_smul_cInftyPoints_def {K : Type u} [Field K] (n : OddNatPos)
    (q : CInftyPoints K) : n • q = frobCInftyPoints n q := by rfl

/-- Galois invariance: over $\mathbb{C}$, `frobCInftyPoints n` strictly commutes with complex
conjugation `conjCInftyPoints` (hence with the quaternionic real structure). -/
theorem frobCInftyPoints_conjCInftyPoints (n : OddNatPos) (q : CInftyPoints ℂ) :
    conjCInftyPoints (frobCInftyPoints n q) = frobCInftyPoints n (conjCInftyPoints q) :=
  Quotient.inductionOn q fun p ↦ by
    rw [← cInftyPointsMk_def p, frobCInftyPoints_mk, conjCInftyPoints_mk, conjCInftyPoints_mk,
      frobCInftyPoints_mk, conjXF12Points_frobXF12Points]

/-- General field formula for `frobCInftyPoints` when $n \equiv 1 \pmod 4$: $z \mapsto z^n$. -/
theorem cInftyPointsEquivOnePoint_frob_of_mod_one {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) {n : OddNatPos}
    (hn1 : n.1 % 4 = 1) (q : CInftyPoints K) :
    cInftyPointsEquivOnePoint hchar iK hiK (frobCInftyPoints n q) =
      OnePoint.map (fun z : K ↦ z ^ n.1) (cInftyPointsEquivOnePoint hchar iK hiK q) := by
  obtain ⟨z, rfl⟩ := (cInftyPointsEquivOnePoint hchar iK hiK).symm.surjective q
  rw [Equiv.apply_symm_apply, cInftyPointsEquivOnePoint_symm, frobCInftyPoints_mk,
    ← (xF12PointsEquivSumOnePoint hchar iK hiK).symm_apply_apply (frobXF12Points n _),
    frobXF12Points_eq_sumOnePoint_of_mod_one hchar iK hiK hn1, Equiv.apply_symm_apply,
    Sum.map_inl, cInftyPointsEquivOnePoint_mk_inl]

/-- General field formula for `frobCInftyPoints` when $n \equiv 3 \pmod 4$:
$z \mapsto -1/z^n$. -/
theorem cInftyPointsEquivOnePoint_frob_of_mod_three {K : Type u} [Field K]
    (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1) {n : OddNatPos}
    (hn3 : n.1 % 4 = 3) (q : CInftyPoints K) :
    cInftyPointsEquivOnePoint hchar iK hiK (frobCInftyPoints n q) =
      weylOnePoint
        (OnePoint.map (fun z : K ↦ z ^ n.1) (cInftyPointsEquivOnePoint hchar iK hiK q)) := by
  obtain ⟨z, rfl⟩ := (cInftyPointsEquivOnePoint hchar iK hiK).symm.surjective q
  rw [Equiv.apply_symm_apply, cInftyPointsEquivOnePoint_symm, frobCInftyPoints_mk,
    ← (xF12PointsEquivSumOnePoint hchar iK hiK).symm_apply_apply (frobXF12Points n _),
    frobXF12Points_eq_sumOnePoint_of_mod_three hchar iK hiK hn3, Equiv.apply_symm_apply,
    Sum.map_inl, Sum.swap_inl, cInftyPointsEquivOnePoint_mk_inr]

/-- Proposition  (`CC.tex:1159-1191`): under
$\mathscr{C}_\infty(\mathbb{C}) \simeq \widehat{\mathbb{C}}$, the descended odd Frobenius action
`frobCInftyPoints n` agrees strictly with the branched dynamical system `oddFrobTwistorMap n`. -/
theorem cInftyComplexEquiv_frobCInftyPoints (n : OddNatPos) (q : CInftyPoints ℂ) :
    cInftyComplexEquiv (frobCInftyPoints n q) = oddFrobTwistorMap n (cInftyComplexEquiv q) := by
  have hchar : ringChar ℂ ≠ 2 := by rw [ringChar.eq_zero]; decide
  rw [cInftyComplexEquiv_def, oddFrobTwistorMap_def]
  rcases odd_mod_four_eq_one_or_three (mem_oddNatPosSubmonoid_iff.1 n.2) with h1 | h3
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    exact cInftyPointsEquivOnePoint_frob_of_mod_one hchar Complex.I Complex.I_sq h1 q
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [cInftyPointsEquivOnePoint_frob_of_mod_three hchar Complex.I Complex.I_sq h3 q,
      weylOnePoint_complex_eq]

/-- Equivariance of `cInftyComplexEquiv` for the `OddNatPos` actions. -/
theorem cInftyComplexEquiv_oddNatPos_smul (n : OddNatPos) (q : CInftyPoints ℂ) :
    cInftyComplexEquiv (n • q) = n • cInftyComplexEquiv q :=
  cInftyComplexEquiv_frobCInftyPoints n q

/-- Explicit formula in `prop:twistor_frobenius` for $n \equiv 1 \pmod 4$: $z \mapsto z^n$. -/
theorem cInftyComplexEquiv_frobCInftyPoints_of_mod_one {n : OddNatPos} (hn : n.1 % 4 = 1)
    (z : ℂ) :
    cInftyComplexEquiv (frobCInftyPoints n (cInftyComplexEquiv.symm (z : OnePoint ℂ))) =
      ((z ^ n.1 : ℂ) : OnePoint ℂ) := by
  rw [cInftyComplexEquiv_frobCInftyPoints, Equiv.apply_symm_apply,
    oddFrobTwistorMap_coe_of_mod_four_eq_one hn]

/-- Explicit formula in `prop:twistor_frobenius` for $n \equiv 3 \pmod 4$ and $z \neq 0$:
$z \mapsto -1/z^n$. -/
theorem cInftyComplexEquiv_frobCInftyPoints_of_mod_three {n : OddNatPos} (hn : n.1 % 4 = 3)
    {z : ℂ} (hz : z ≠ 0) :
    cInftyComplexEquiv (frobCInftyPoints n (cInftyComplexEquiv.symm (z : OnePoint ℂ))) =
      ((-1 / z ^ n.1 : ℂ) : OnePoint ℂ) := by
  rw [cInftyComplexEquiv_frobCInftyPoints, Equiv.apply_symm_apply,
    oddFrobTwistorMap_coe_of_mod_four_eq_three hn hz]

/-- Under $\mathscr{C}_\infty(\mathbb{C}) \simeq \mathbb{CP}^1$, `frobCInftyPoints n` corresponds
to the conjugate of `oddFrobTwistorMap n` and strictly commutes with
`TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0`. -/
theorem cInftyComplexEquivCP1_frobCInftyPoints (n : OddNatPos) (q : CInftyPoints ℂ) :
    cInftyComplexEquivCP1 (frobCInftyPoints n q) =
      onePointComplexHomeomorphCP1 (oddFrobTwistorMap n (cInftyComplexEquiv q)) := by
  rw [cInftyComplexEquivCP1_def, Equiv.trans_apply, cInftyComplexEquiv_frobCInftyPoints]; rfl

/-- Twistor real-structure commutation on $\mathbb{CP}^1$: `cInftyComplexEquivCP1` conjugates
`frobCInftyPoints n` and `conjCInftyPoints` into commuting maps. -/
theorem cInftyComplexEquivCP1_frob_twistorInvolution (n : OddNatPos) (q : CInftyPoints ℂ) :
    TauCeti.QuaternionicProjectiveSpace.twistorInvolution 0
        (cInftyComplexEquivCP1 (frobCInftyPoints n q)) =
      cInftyComplexEquivCP1 (frobCInftyPoints n (conjCInftyPoints q)) := by
  rw [← cInftyComplexEquivCP1_conjCInftyPoints, frobCInftyPoints_conjCInftyPoints]

/-! ### 4. Adams $\Omega_{\mathrm{spatial}}$-interaction and ramification-at-$2$ obstruction -/

private lemma tf_xF12Points_eq_of_charts {K : Type u} [Field K] {p q : XF12Points K}
    (h2 : ∀ hchar : ringChar K = 2,
      xF12PointsEquivOnePoint_of_charTwo hchar p = xF12PointsEquivOnePoint_of_charTwo hchar q)
    (hsum : ∀ (hchar : ringChar K ≠ 2) (iK : K) (hiK : iK ^ 2 = -1),
      xF12PointsEquivSumOnePoint hchar iK hiK p = xF12PointsEquivSumOnePoint hchar iK hiK q) :
    p = q := by
  classical
  by_cases hsqrt : ∃ iK : K, iK ^ 2 = -1
  · by_cases hchar : ringChar K = 2
    · exact (xF12PointsEquivOnePoint_of_charTwo hchar).injective (h2 hchar)
    · exact (xF12PointsEquivSumOnePoint hchar hsqrt.choose hsqrt.choose_spec).injective
        (hsum hchar hsqrt.choose hsqrt.choose_spec)
  · exact (isEmpty_xF12Points_of_no_sqrt_neg_one hsqrt).elim p

/-- On $\mathcal{X}(K)$, $\mathrm{Fr}_n(l \cdot p) = l^n \cdot \mathrm{Fr}_n(p)$ (`CC.tex:1041`). -/
theorem frobXF12Points_omegaSmul {K : Type u} [Field K] (n : OddNatPos)
    (l : p1AlgGeneric.{u} ⟶ emOverF12 K) (p : XF12Points K) :
    frobXF12Points n (l • p) = (l ^ n.1) • frobXF12Points n p := by
  refine tf_xF12Points_eq_of_charts (fun hchar ↦ ?_) (fun hchar iK hiK ↦ ?_)
  · simp only [omega_smul_def, frobXF12Points_charTwo hchar, omegaSmulXF12Points_charTwo hchar,
      map_pow]
    induction xF12PointsEquivOnePoint_of_charTwo hchar p using OnePoint.rec with
    | infty => rfl
    | coe z => simp [Units.val_pow_eq_pow_val, mul_pow]
  · rcases odd_mod_four_eq_one_or_three (mem_oddNatPosSubmonoid_iff.1 n.2) with h1 | h3
    · simp only [omega_smul_def, frobXF12Points_eq_sumOnePoint_of_mod_one hchar iK hiK h1,
        omegaSmulXF12Points_eq_sumOnePoint hchar iK hiK, map_pow]
      cases xF12PointsEquivSumOnePoint hchar iK hiK p with
      | inl z => induction z using OnePoint.rec <;> simp [Units.val_pow_eq_pow_val, mul_pow]
      | inr z => induction z using OnePoint.rec <;> simp [Units.val_pow_eq_pow_val, mul_pow]
    · simp only [omega_smul_def, frobXF12Points_eq_sumOnePoint_of_mod_three hchar iK hiK h3,
        omegaSmulXF12Points_eq_sumOnePoint hchar iK hiK, map_pow]
      cases xF12PointsEquivSumOnePoint hchar iK hiK p with
      | inl z => induction z using OnePoint.rec <;> simp [Units.val_pow_eq_pow_val, mul_pow]
      | inr z => induction z using OnePoint.rec <;> simp [Units.val_pow_eq_pow_val, mul_pow]

/-- On $\mathscr{C}_\infty(\mathbb{C})$, for $n \equiv 1 \pmod 4$,
$\mathrm{Fr}_n(\lambda \cdot q) = \lambda^n \cdot \mathrm{Fr}_n(q)$. -/
theorem frobCInftyPoints_omegaSmul_of_mod_one {n : OddNatPos} (hn : n.1 % 4 = 1)
    (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ) (q : CInftyPoints ℂ) :
    frobCInftyPoints n (omegaSmulCInftyPoints_complex l q) =
      omegaSmulCInftyPoints_complex (l ^ n.1) (frobCInftyPoints n q) := by
  apply cInftyComplexEquiv.injective
  rw [cInftyComplexEquiv_frobCInftyPoints, cInftyComplexEquiv_omegaSmul,
    cInftyComplexEquiv_omegaSmul, cInftyComplexEquiv_frobCInftyPoints, map_pow,
    oddFrobTwistorMap_def, oddFrobTwistorMap_def]
  simp only [hn, ↓reduceIte]
  induction cInftyComplexEquiv q using OnePoint.rec with
  | infty => simp
  | coe z => simp [units_smul_coe, Units.val_pow_eq_pow_val, mul_pow]

/-- On $\mathscr{C}_\infty(\mathbb{C})$, for $n \equiv 3 \pmod 4$,
$\mathrm{Fr}_n(\lambda \cdot q) = \lambda^{-n} \cdot \mathrm{Fr}_n(q)$: Frobenius inversion of
sheets flips the $\mathbb{C}^\times$-weight. -/
theorem frobCInftyPoints_omegaSmul_of_mod_three {n : OddNatPos} (hn : n.1 % 4 = 3)
    (l : p1AlgGeneric.{0} ⟶ emOverF12 ℂ) (q : CInftyPoints ℂ) :
    frobCInftyPoints n (omegaSmulCInftyPoints_complex l q) =
      omegaSmulCInftyPoints_complex (l⁻¹ ^ n.1) (frobCInftyPoints n q) := by
  apply cInftyComplexEquiv.injective
  rw [cInftyComplexEquiv_frobCInftyPoints, cInftyComplexEquiv_omegaSmul,
    cInftyComplexEquiv_omegaSmul, cInftyComplexEquiv_frobCInftyPoints, map_pow, map_inv]
  have hne : n.1 % 4 ≠ 1 := by omega
  simp only [oddFrobTwistorMap_def, hne, ↓reduceIte]
  let lam : ℂ := (omegaSpatialComplexEquiv l : ℂˣ)
  have hlam : lam ≠ 0 := Units.ne_zero _
  induction cInftyComplexEquiv q using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [zero_pow n.ne_zero]
    · have hlamz : ((omegaSpatialComplexEquiv l : ℂˣ) : ℂ) * z ≠ 0 := mul_ne_zero hlam hz
      simp only [units_smul_coe, OnePoint.map_some]
      rw [weylComplexInvolution_coe (pow_ne_zero n.1 hlamz),
        weylComplexInvolution_coe (pow_ne_zero n.1 hz), units_smul_coe]
      congr 1
      simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, mul_pow, mul_inv, inv_pow]
      ring

private lemma not_exists_even_pow_bombelli_endomorphism {M : Type u} [CommMonoidWithZero M]
    [Nontrivial M] {n : ℕ} (hn : Even n) :
    ¬ ∃ φ : bombelliAlg M ⟶ bombelliAlg M,
      ∀ x : (bombelliAlg M).toSAlgebra.Obj1, φ.toHom.toObj1Hom x = x ^ n := by
  let _ : CommMonoidWithZero (bombelliAlg M).toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 (bombelliAlg M).toSAlgebra (bombelliAlg M).isComm
  rintro ⟨φ, hφ⟩; obtain ⟨m, rfl⟩ := hn
  have h1 : f12AlgEps (bombelliAlg M) = (1 : (bombelliAlg M).toSAlgebra.Obj1) :=
    (f12AlgEps_map φ).symm.trans ((hφ _).trans (by rw [← two_mul, pow_mul, f12AlgEps_sq, one_pow]))
  have hval := congrArg SAlgebra.Obj1.val h1
  rw [f12AlgEps_val, SAlgebra.Obj1.one_val] at hval
  change (bombelliAlg M).structureHom.toHom.app 1 (ULift.up (SpmElem.mkSign (-1) 1)) = _ at hval
  rw [bombelliAlg_structureHom_mkSign, signToBombelliMu4_neg_one] at hval
  change SphericalElem.mk (MonoidWithZeroSmash.smashMk mu4Eps.{u} (1 : M)) (0 : Fin 1).succ =
    SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) (1 : M))
      (0 : Fin 1).succ at hval
  have hsm := (SphericalElem.mk_inj (fun hz ↦ by
    rcases MonoidWithZeroSmash.smashMk_eq_zero_iff.1 hz with h0 | h0
    · exact mu4Eps_ne_zero h0
    · exact one_ne_zero h0) hval).1
  obtain ⟨hc, _⟩ := MonoidWithZeroSmash.smashMk_inj mu4Eps_ne_zero one_ne_zero hsm
  exact (by decide : (2 : ZMod 4) ≠ 0) (WithZero.exp_injective (congrArg ULift.down hc))

/-- Ramification-at-$2$ obstruction on `xAlgPlus`: no $\mathbf{F}_{1^2}$-algebra endomorphism
acts as $x \mapsto x^n$ on level $1$ for any even $n$. -/
theorem not_exists_even_pow_xAlgPlus_endomorphism {n : ℕ} (hn : Even n) :
    ¬ ∃ φ : xAlgPlus.{u} ⟶ xAlgPlus.{u},
      ∀ x : xAlgPlus.{u}.toSAlgebra.Obj1, φ.toHom.toObj1Hom x = x ^ n :=
  not_exists_even_pow_bombelli_endomorphism hn

/-- Ramification-at-$2$ obstruction on `xAlgMinus`: no $\mathbf{F}_{1^2}$-algebra endomorphism
acts as $x \mapsto x^n$ on level $1$ for any even $n$. -/
theorem not_exists_even_pow_xAlgMinus_endomorphism {n : ℕ} (hn : Even n) :
    ¬ ∃ φ : xAlgMinus.{u} ⟶ xAlgMinus.{u},
      ∀ x : xAlgMinus.{u}.toSAlgebra.Obj1, φ.toHom.toObj1Hom x = x ^ n :=
  not_exists_even_pow_bombelli_endomorphism hn

/-- Ramification-at-$2$ obstruction on `xAlgGeneric`: no $\mathbf{F}_{1^2}$-algebra endomorphism
acts as $x \mapsto x^n$ on level $1$ for any even $n$. -/
theorem not_exists_even_pow_xAlgGeneric_endomorphism {n : ℕ} (hn : Even n) :
    ¬ ∃ φ : xAlgGeneric.{u} ⟶ xAlgGeneric.{u},
      ∀ x : xAlgGeneric.{u}.toSAlgebra.Obj1, φ.toHom.toObj1Hom x = x ^ n :=
  not_exists_even_pow_bombelli_endomorphism hn

/-- Ramification-at-$2$ obstruction on `xAlgTop`: no $\mathbf{F}_{1^2}$-algebra endomorphism
acts as $x \mapsto x^n$ on level $1$ for any even $n$ (`CC.tex:1153-1156`). -/
theorem not_exists_even_pow_xAlgTop_endomorphism {n : ℕ} (hn : Even n) :
    ¬ ∃ φ : xAlgTop.{u} ⟶ xAlgTop.{u},
      ∀ x : xAlgTop.{u}.toSAlgebra.Obj1, φ.toHom.toObj1Hom x = x ^ n := by
  let _ := SAlgebra.commMonoidWithZeroObj1 xAlgTop.{u}.toSAlgebra xAlgTop.{u}.isComm
  rintro ⟨φ, hφ⟩; obtain ⟨m, rfl⟩ := hn
  have h1 : f12AlgEps xAlgTop.{u} = 1 :=
    (f12AlgEps_map φ).symm.trans ((hφ _).trans (by rw [← two_mul, pow_mul, f12AlgEps_sq, one_pow]))
  have hfst := congrArg (CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u}).toHom.toObj1Hom h1
  rw [f12AlgEps_map, map_one] at hfst
  have hval := congrArg SAlgebra.Obj1.val hfst
  rw [f12AlgEps_val, SAlgebra.Obj1.one_val] at hval
  change (bombelliAlg ZGe0Mon.{u}).structureHom.toHom.app 1
      (ULift.up (SpmElem.mkSign (-1) 1)) = _ at hval
  rw [bombelliAlg_structureHom_mkSign, signToBombelliMu4_neg_one] at hval
  change SphericalElem.mk (MonoidWithZeroSmash.smashMk mu4Eps.{u} (1 : ZGe0Mon.{u}))
      (0 : Fin 1).succ =
    SphericalElem.mk (MonoidWithZeroSmash.smashMk (1 : BombelliMu4.{u}) (1 : ZGe0Mon.{u}))
      (0 : Fin 1).succ at hval
  have hsm := (SphericalElem.mk_inj (fun hz ↦ by
    rcases MonoidWithZeroSmash.smashMk_eq_zero_iff.1 hz with h0 | h0
    · exact mu4Eps_ne_zero h0
    · exact one_ne_zero h0) hval).1
  obtain ⟨hc, _⟩ := MonoidWithZeroSmash.smashMk_inj mu4Eps_ne_zero one_ne_zero hsm
  exact (by decide : (2 : ZMod 4) ≠ 0) (WithZero.exp_injective (congrArg ULift.down hc))

/-- Concrete non-vacuity check for `prop:twistor_frobenius`: at $z = 2 \in \mathbb{C}$,
$\mathrm{Fr}_3(2) = -1/8$ whereas $\mathrm{Fr}_5(2) = 32$. -/
theorem ex_frobCInftyPoints_three_five :
    cInftyComplexEquiv
        (frobCInftyPoints ⟨3, mem_oddNatPosSubmonoid_iff.2 (by decide)⟩
          (cInftyComplexEquiv.symm ((2 : ℂ) : OnePoint ℂ))) =
      (((-1 / 8 : ℂ) : ℂ) : OnePoint ℂ) ∧
    cInftyComplexEquiv
        (frobCInftyPoints ⟨5, mem_oddNatPosSubmonoid_iff.2 (by decide)⟩
          (cInftyComplexEquiv.symm ((2 : ℂ) : OnePoint ℂ))) =
      (((32 : ℂ) : ℂ) : OnePoint ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [cInftyComplexEquiv_frobCInftyPoints_of_mod_three rfl (by norm_num)]
    congr 1; norm_num
  · rw [cInftyComplexEquiv_frobCInftyPoints_of_mod_one rfl]
    congr 1; norm_num

end Papers.arxiv_2609_00299

end
