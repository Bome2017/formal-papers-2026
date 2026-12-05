module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmett Lennen, "Dimension bounds for
   relative character varieties on the projective line with three punctures $G=GL(r), O(r),
   Sp(r)$", arXiv:2602.16877, https://arxiv.org/abs/2602.16877. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16877.QuadNilpotent
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
import PaperLib.LinearAlgebra.Endomorphism.CayleyTransform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Charpoly.Dual

/-!
# Classical Lie Algebra and Isometry Centralizer Dimensions

This module extends the Kraft–Procesi nilpotent centralizer dimension formula from
`Papers.arxiv_2602_16877.QuadNilpotent` via Cayley transforms and generalized eigenspace block
traces to arbitrary isometries $g \in G_\varepsilon$ ($G_1 = O(r)$, $G_{-1} = Sp(r)$), and
constructs the canonical normalized `QuadColumn` invariant of a classical isometry.

## Main declarations

* `Papers.arxiv_2602_16877.two_mul_finrank_skewAdjointSubmodule`: classical Lie algebra dimension
  $2 \dim \mathfrak{g}(B) = (\dim V)^2 - \varepsilon \dim V$ on Mathlib's `B.skewAdjointSubmodule`.
* `Papers.arxiv_2602_16877.isometryLieCentralizer`: the $B$-skew-adjoint Lie algebra
  centralizer of a $B$-isometry $g \in B.\mathrm{isometryGroup}$.
* `Papers.arxiv_2602_16877.quadColumnOfIsometry`,
  `Papers.arxiv_2602_16877.quadColumnOfIsometry_isNormalized`,
  `Papers.arxiv_2602_16877.quadColumnOfIsometry_toPartition`,
  `Papers.arxiv_2602_16877.quadColumnOfIsometry_conj`: canonical normalized `QuadColumn`
  attached to a $B$-isometry and its conjugacy invariance.
* `Papers.arxiv_2602_16877.two_mul_finrank_isometryLieCentralizer`,
  `Papers.arxiv_2602_16877.two_mul_isometryOrbitDim`: exact centralizer and conjugacy-class
  dimension formulas feeding Proposition 2.10 (Simpson Proposition 2.5).

## Source correspondence

* `sec/2_minchar.tex` (half-unital vs. paired eigenvalues and centralizer / conjugacy-class
  dimension formula underlying Proposition 2.10 / Simpson Proposition 2.5)
* Formalized against `arXiv:2602.16877` (2026-02-18).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_16877

section IsometryCentralizer

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Dimension of the classical Lie algebra `B.skewAdjointSubmodule`**: for a nondegenerate
$\varepsilon$-symmetric bilinear form $B$ on $V$,
$2 \dim \mathfrak{g}(B) = (\dim V)^2 - \varepsilon \dim V$. -/
theorem two_mul_finrank_skewAdjointSubmodule [FiniteDimensional ℂ V] {ε : ℤˣ}
    (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate)
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) :
    2 * (Module.finrank ℂ B.skewAdjointSubmodule : ℤ) =
      (Module.finrank ℂ V : ℤ) ^ 2 - (ε : ℤ) * (Module.finrank ℂ V : ℤ) := by
  have hnil := two_mul_finrank_bilinSkewCentralizer_nilpotent B hB hsym
    B.skewAdjointSubmodule.zero_mem IsNilpotent.zero
  rw [show bilinSkewCentralizer B (0 : Module.End ℂ V) = B.skewAdjointSubmodule by
        ext X; rw [mem_bilinSkewCentralizer_iff, mem_skewAdjointSubmodule_iff]; simp,
    multisetAltSum_conjugate_parts,
    show sumSqParts ((0 : Module.End ℂ V).jordanPartition IsNilpotent.zero).conjugate =
        (Module.finrank ℂ V) ^ 2 by
      rw [sumSqParts_def,
        ← Module.End.finrank_centralizer_eq_sum_sq_conjugate_jordanPartition (0 : Module.End ℂ V)
          IsNilpotent.zero,
        show Subalgebra.centralizer ℂ {(0 : Module.End ℂ V)} = ⊤ by
          ext g; simp [Subalgebra.mem_centralizer_iff],
        (Subalgebra.topEquiv.toLinearEquiv).finrank_eq, Module.finrank_linearMap, sq],
    show (((0 : Module.End ℂ V).jordanPartition IsNilpotent.zero).parts.filter
        (· % 2 = 1)).card = Module.finrank ℂ V by
      rw [Module.End.jordanPartition_zero, TauCeti.Nat.Partition.ones_parts,
        Multiset.filter_eq_self.mpr fun a ha => by rw [Multiset.eq_of_mem_replicate ha],
        Multiset.card_replicate]] at hnil
  exact hnil

/-- The $B$-skew-adjoint Lie algebra centralizer of an isometry $g \in B.\mathrm{isometryGroup}$. -/
def isometryLieCentralizer (B : LinearMap.BilinForm ℂ V) (g : B.isometryGroup) :
    Submodule ℂ (Module.End ℂ V) :=
  bilinSkewCentralizer B (g : V ≃ₗ[ℂ] V).toLinearMap

@[simp]
theorem mem_isometryLieCentralizer_iff (B : LinearMap.BilinForm ℂ V) (g : B.isometryGroup)
    (X : Module.End ℂ V) :
    X ∈ isometryLieCentralizer B g ↔
      (∀ x y, B (X x) y + B x (X y) = 0) ∧
        (g : V ≃ₗ[ℂ] V).toLinearMap * X = X * (g : V ≃ₗ[ℂ] V).toLinearMap :=
  mem_bilinSkewCentralizer_iff B _ X

/-- Canonical half-choice on $\mathbb{C} \setminus \{0, \pm 1\}$ selecting one representative
from each pair $\{z, z^{-1}\}$, handling both non-real numbers and negative reals $z < -1$. -/
def isPosHalfEig (z : ℂ) : Prop :=
  0 < z.im ∨ (z.im = 0 ∧ (1 < z.re ∨ z.re < -1))

/-- `isPosHalfEig` is decidable classically. -/
noncomputable instance instDecidablePredIsPosHalfEig : DecidablePred isPosHalfEig :=
  Classical.decPred _

/-- Helper: `z ≠ z⁻¹` and `isPosHalfEig z ↔ ¬ isPosHalfEig z⁻¹` for `z ≠ 0, 1, -1`. -/
private theorem isPosHalfEig_inv_iff {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzm1 : z ≠ -1) :
    (isPosHalfEig z ↔ ¬ isPosHalfEig z⁻¹) ∧ z ≠ z⁻¹ := by
  have hne : z ≠ z⁻¹ := fun h => by
    have hzz : z * z = 1 := by have := congrArg (z * ·) h; rwa [mul_inv_cancel₀ hz0] at this
    rcases mul_eq_zero.mp (by linear_combination hzz : (z - 1) * (z + 1) = 0) with h2 | h2
    · exact hz1 (sub_eq_zero.mp h2)
    · exact hzm1 (eq_neg_of_add_eq_zero_left h2)
  refine ⟨?_, hne⟩
  have him_inv : z⁻¹.im = -z.im / Complex.normSq z := Complex.inv_im z
  have hnorm_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
  by_cases him : 0 < z.im
  · have hneg : z⁻¹.im < 0 := him_inv ▸ div_neg_of_neg_of_pos (neg_lt_zero.mpr him) hnorm_pos
    simp only [isPosHalfEig, him, true_or, true_iff, not_or, not_lt, not_and]
    exact ⟨hneg.le, fun h => (hneg.ne h).elim⟩
  · by_cases him0 : z.im = 0
    · have hzre : z = (z.re : ℂ) := Complex.ext rfl him0
      have hre0 : z.re ≠ 0 := fun h => hz0 (by rw [hzre, h, Complex.ofReal_zero])
      have hre1 : z.re ≠ 1 := fun h => hz1 (by rw [hzre, h, Complex.ofReal_one])
      have hrem1 : z.re ≠ -1 := fun h =>
        hzm1 (by rw [hzre, h, Complex.ofReal_neg, Complex.ofReal_one])
      have hinv_re : z⁻¹.re = z.re⁻¹ := by
        rw [Complex.inv_re,
          show Complex.normSq z = z.re * z.re by simp [Complex.normSq_apply, him0],
          div_mul_eq_div_div, div_self hre0, one_div]
      have hinv_im : z⁻¹.im = 0 := by simp [him_inv, him0]
      simp only [isPosHalfEig, him0, lt_irrefl, false_or, true_and, hinv_im, hinv_re]
      rcases lt_or_gt_of_ne hre0 with hlt0 | hgt0
      · have hlt1 : 1 < (-z.re)⁻¹ ↔ -z.re < 1 := one_lt_inv₀ (neg_pos.mpr hlt0)
        rw [inv_neg] at hlt1
        have hnot1 : ¬ (1 < z.re) := by linarith
        have hnot2 : ¬ (1 < z.re⁻¹) := by have := inv_lt_zero.mpr hlt0; linarith
        simp only [hnot1, hnot2, false_or]
        refine ⟨fun h hlt => by have := hlt1.mp (by linarith); linarith, fun h => ?_⟩
        have h1 : ¬ (-z.re < 1) := fun hlt => h (by have := hlt1.mpr hlt; linarith)
        exact lt_of_le_of_ne (by linarith) hrem1
      · have hnot1 : ¬ (z.re < -1) := by linarith
        have hnot2 : ¬ (z.re⁻¹ < -1) := by have := inv_pos.mpr hgt0; linarith
        simp only [hnot1, hnot2, or_false]; rw [one_lt_inv₀ hgt0]
        exact ⟨fun h => not_lt_of_gt h, fun h => lt_of_le_of_ne (not_lt.mp h) hre1.symm⟩
    · have him_inv_pos : 0 < z⁻¹.im :=
        him_inv ▸ div_pos (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp him) him0)) hnorm_pos
      simp only [isPosHalfEig, him, him0, false_and, or_self, him_inv_pos, true_or,
        not_true_eq_false]

/-- Helper: `B`-isometry orthogonality of generalized eigenspaces whenever `z * w ≠ 1`. -/
theorem maxGenEigenspace_orthogonal_of_isometry {B : LinearMap.BilinForm ℂ V}
    {g : Module.End ℂ V} (hg : TauCeti.BilinForm.IsIsometry B g) {z w : ℂ} (hzw : z * w ≠ 1) :
    ∀ x ∈ g.maxGenEigenspace z, ∀ y ∈ g.maxGenEigenspace w, B x y = 0 := by
  intro x hx y hy; rw [Module.End.mem_maxGenEigenspace] at hx hy
  obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy
  have hmain : ∀ a b : ℕ, ∀ u v : V,
      ((g - z • (1 : Module.End ℂ V)) ^ a) u = 0 →
      ((g - w • (1 : Module.End ℂ V)) ^ b) v = 0 → B u v = 0 := by
    intro a; induction a with
    | zero =>
      intro _ u _ hu _; simp only [pow_zero, one_apply_eq_self] at hu
      rw [hu, LinearMap.BilinForm.zero_left]
    | succ a iha =>
      intro b; induction b with
      | zero =>
        intro _ v _ hv; simp only [pow_zero, one_apply_eq_self] at hv
        rw [hv, LinearMap.BilinForm.zero_right]
      | succ b ihb =>
        intro u v hu hv
        set Tz : Module.End ℂ V := g - z • 1; set Tw : Module.End ℂ V := g - w • 1
        have hTz_u : (Tz ^ a) (Tz u) = 0 := by rwa [← mul_apply_eq_comp, ← pow_succ]
        have hTw_v : (Tw ^ b) (Tw v) = 0 := by rwa [← mul_apply_eq_comp, ← pow_succ]
        have hiso := hg.apply u v
        rw [show g u = Tz u + z • u by simp [Tz], show g v = Tw v + w • v by simp [Tw],
          LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
          LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
          LinearMap.BilinForm.smul_left, iha b _ _ hTz_u hTw_v, iha (b + 1) _ _ hTz_u hv,
          ihb _ _ hu hTw_v] at hiso
        simp only [mul_zero, add_zero, zero_add] at hiso
        exact (mul_eq_zero.mp (by linear_combination -hiso : (1 - z * w) * B u v = 0)).resolve_left
          (sub_ne_zero.mpr hzw.symm)
  exact hmain m n x y hm hn

section FiniteDimIsometry

variable [FiniteDimensional ℂ V]

/-- Helper: `B x y = 0` for all `y : V` if it holds on every generalized eigenspace in
`eigFinset T`. -/
private theorem bilin_eq_zero_of_forall_eigFinset {B : LinearMap.BilinForm ℂ V}
    (T : Module.End ℂ V) (x : V)
    (h : ∀ w ∈ eigFinset T, ∀ y ∈ T.maxGenEigenspace w, B x y = 0) (y : V) : B x y = 0 := by
  rw [← (maxGenEigenspacePiEquiv T).apply_symm_apply y, maxGenEigenspacePiEquiv_apply,
    LinearMap.BilinForm.sum_right]
  exact Finset.sum_eq_zero fun w _ => h w.1 w.2 _ ((maxGenEigenspacePiEquiv T).symm y w).2

/-- Helper: if `g` is an isometry of a nondegenerate form and `z ∈ eigFinset g`, then `z ≠ 0` and
`z⁻¹ ∈ eigFinset g`. -/
theorem eigFinset_isometry_nonzero_and_inv {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (g : B.isometryGroup) {z : ℂ} (hz : z ∈ eigFinset (g : V ≃ₗ[ℂ] V).toLinearMap) :
    z ≠ 0 ∧ z⁻¹ ∈ eigFinset (g : V ≃ₗ[ℂ] V).toLinearMap := by
  set T : Module.End ℂ V := (g : V ≃ₗ[ℂ] V).toLinearMap
  have hT_iso : TauCeti.BilinForm.IsIsometry B T := LinearMap.BilinForm.mem_isometryGroup.mp g.2
  have hz0 : z ≠ 0 := by
    rintro rfl; rw [mem_eigFinset_iff] at hz; obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    exact hv.2 ((g : V ≃ₗ[ℂ] V).map_eq_zero_iff.mp (by simpa [T] using hv.apply_eq_smul))
  refine ⟨hz0, ?_⟩
  rw [mem_eigFinset_iff_maxGenEigenspace_ne_bot] at hz ⊢; intro hbot
  refine hz (le_bot_iff.mp fun x hx => hB.1 x <| bilin_eq_zero_of_forall_eigFinset T x
    fun w _ u hu => ?_)
  by_cases hzw : z * w = 1
  · have hu0 : u = 0 := by
      rw [eq_inv_of_mul_eq_one_right hzw, hbot, Submodule.mem_bot] at hu; exact hu
    rw [hu0, LinearMap.BilinForm.zero_right]
  · exact maxGenEigenspace_orthogonal_of_isometry hT_iso hzw x hx u hu

/-- Helper: `B.restrict S` is nondegenerate whenever `B` is reflexive and nondegenerate and `S` is
orthogonal to all generalized eigenspaces not contained in `S`. -/
private theorem restrict_nondegenerate_of_horth {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hrefl : B.IsRefl) (T : Module.End ℂ V) (S : Submodule ℂ V)
    (horth : ∀ w ∈ eigFinset T,
      (∀ x ∈ S, ∀ y ∈ T.maxGenEigenspace w, B x y = 0) ∨ T.maxGenEigenspace w ≤ S) :
    (B.restrict S).Nondegenerate := by
  have hsepL : (B.restrict S).SeparatingLeft := fun ⟨x, hxS⟩ hx =>
    Subtype.ext (hB.1 x <| bilin_eq_zero_of_forall_eigFinset T x fun w hw u hu =>
      (horth w hw).elim (fun h => h x hxS u hu) (fun hle => hx ⟨u, hle hu⟩))
  exact ⟨hsepL, fun x hx => hsepL x fun y => hrefl y x (hx y)⟩

/-- Helper: `B` induces a dual linear equivalence `V_z ≃ₗ[ℂ] Dual(V_{z⁻¹})`. -/
private noncomputable def pairingEquivDual {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (hrefl : B.IsRefl) {T : Module.End ℂ V} (hT_iso : TauCeti.BilinForm.IsIsometry B T) (z : ℂ) :
    T.maxGenEigenspace z ≃ₗ[ℂ] Module.Dual ℂ (T.maxGenEigenspace z⁻¹) :=
  let Vz := T.maxGenEigenspace z; let Vw := T.maxGenEigenspace z⁻¹
  have hpairL : ∀ {μ : ℂ} {x : V}, x ∈ T.maxGenEigenspace μ →
      (∀ y ∈ T.maxGenEigenspace μ⁻¹, B x y = 0) → x = 0 := fun hx hxy =>
    hB.1 _ <| bilin_eq_zero_of_forall_eigFinset T _ fun w _ v hv =>
      if hzw : _ * w = 1 then hxy v (eq_inv_of_mul_eq_one_right hzw ▸ hv)
      else maxGenEigenspace_orthogonal_of_isometry hT_iso hzw _ hx v hv
  let P : Vz →ₗ[ℂ] Module.Dual ℂ Vw :=
    { toFun := fun x =>
        { toFun := fun y => B x.1 y.1, map_add' := fun _ _ => LinearMap.BilinForm.add_right _ _ _
          map_smul' := fun _ _ => by simp }
      map_add' := fun _ _ => by ext y; simp
      map_smul' := fun _ _ => by ext y; simp }
  let Q : Vw →ₗ[ℂ] Module.Dual ℂ Vz :=
    { toFun := fun y =>
        { toFun := fun x => B x.1 y.1, map_add' := fun _ _ => LinearMap.BilinForm.add_left _ _ _
          map_smul' := fun _ _ => by simp }
      map_add' := fun _ _ => by ext x; simp
      map_smul' := fun _ _ => by ext x; simp }
  have hPinj : Function.Injective P := (injective_iff_map_eq_zero P).mpr fun x hx =>
    Subtype.ext (hpairL x.2 fun y hy => DFunLike.congr_fun hx ⟨y, hy⟩)
  have hQinj : Function.Injective Q := (injective_iff_map_eq_zero Q).mpr fun y hy =>
    Subtype.ext (hpairL y.2 fun x hx =>
      hrefl x y.1 (DFunLike.congr_fun hy ⟨x, by rwa [inv_inv] at hx⟩))
  have hdim : Module.finrank ℂ Vz = Module.finrank ℂ (Module.Dual ℂ Vw) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hPinj
    have h2 := LinearMap.finrank_le_finrank_of_injective hQinj
    rw [Subspace.dual_finrank_eq] at h1 h2 ⊢; exact le_antisymm h1 h2
  LinearEquiv.ofBijective P
    ⟨hPinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hPinj⟩

/-- Helper: equal partition parts imply equal conjugate partition parts. -/
private theorem partition_conjugate_parts_congr {a b : ℕ} (p : Nat.Partition a)
    (q : Nat.Partition b) (hpq : p.parts = q.parts) : p.conjugate.parts = q.conjugate.parts := by
  have hab : a = b := by rw [← p.parts_sum, ← q.parts_sum, hpq]
  subst hab; rw [Nat.Partition.ext hpq]

/-- Helper: `B` pairs `T.maxGenEigenspace z` and `T.maxGenEigenspace z⁻¹` nondegenerately, so
their dual Jordan partitions agree for any isometry `g`. -/
theorem dualJordanPartsOn_inv_eq {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (hrefl : B.IsRefl) (g : B.isometryGroup) (z : ℂ) :
    dualJordanPartsOn (g : V ≃ₗ[ℂ] V).toLinearMap z =
      dualJordanPartsOn (g : V ≃ₗ[ℂ] V).toLinearMap z⁻¹ := by
  set T : Module.End ℂ V := (g : V ≃ₗ[ℂ] V).toLinearMap
  have hT_iso : TauCeti.BilinForm.IsIsometry B T := LinearMap.BilinForm.mem_isometryGroup.mp g.2
  by_cases hz : z ∈ eigFinset T
  · have ⟨hz0, _⟩ := eigFinset_isometry_nonzero_and_inv hB g hz
    by_cases heqz : z = z⁻¹
    · rw [← heqz]
    · set Vz := T.maxGenEigenspace z; set Vw := T.maxGenEigenspace z⁻¹
      let eP := pairingEquivDual hB hrefl hT_iso z
      have hsymm_T (u : V) : (g : V ≃ₗ[ℂ] V).symm (T u) = u := (g : V ≃ₗ[ℂ] V).symm_apply_apply u
      have hT_symm (u : V) : T ((g : V ≃ₗ[ℂ] V).symm u) = u := (g : V ≃ₗ[ℂ] V).apply_symm_apply u
      have hcomm : Commute T (g : V ≃ₗ[ℂ] V).symm.toLinearMap := LinearMap.ext fun u => by simp [T]
      let TwInv : Module.End ℂ Vw :=
        (g : V ≃ₗ[ℂ] V).symm.toLinearMap.restrict (T.mapsTo_maxGenEigenspace_of_comm hcomm z⁻¹)
      let Nz := nilpotentPartOnMaxGen T z; let Nw := nilpotentPartOnMaxGen T z⁻¹
      let Sw : Module.End ℂ Vw := TwInv - z • 1
      have hNw_val (w : Vw) : (Nw w : V) = T w.1 - z⁻¹ • w.1 := by
        dsimp only [Nw]; rw [nilpotentPartOnMaxGen_eq_sub]; simp
      have hNz_Sw : eP.conj Nz = Sw.dualMap := LinearMap.ext fun φ => LinearMap.ext fun y => by
        let x : Vz := eP.symm φ
        have hlhs : eP.conj Nz φ y = B (T x.1 - z • x.1) y.1 := by
          rw [LinearEquiv.conj_apply_apply]; change B (nilpotentPartOnMaxGen T z x).1 y.1 = _
          rw [nilpotentPartOnMaxGen_eq_sub]; simp
        have hrhs : Sw.dualMap φ y = B x.1 ((g : V ≃ₗ[ℂ] V).symm y.1 - z • y.1) := by
          rw [LinearMap.dualMap_apply, ← eP.apply_symm_apply φ]; rfl
        have hiso : B (T x.1) y.1 = B x.1 ((g : V ≃ₗ[ℂ] V).symm y.1) := by
          have h1 := hT_iso.apply x.1 ((g : V ≃ₗ[ℂ] V).symm y.1); rwa [hT_symm] at h1
        rw [hlhs, hrhs, LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.sub_right, LinearMap.BilinForm.smul_right, hiso]
      have hNw_eq : Sw = (-z • TwInv) * Nw := by
        ext ⟨y, hy⟩; rw [mul_apply_eq_comp]
        change (g : V ≃ₗ[ℂ] V).symm y - z • y = -z • (g : V ≃ₗ[ℂ] V).symm (Nw ⟨y, hy⟩ : V)
        rw [hNw_val, map_sub, map_smul, hsymm_T, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hz0,
          neg_one_smul, sub_neg_eq_add, neg_smul, add_comm, sub_eq_add_neg]
      have hUnit : IsUnit (-z • TwInv) := by
        refine ⟨⟨-z • TwInv, -z⁻¹ • restrictOnMaxGen T z⁻¹, ?_, ?_⟩, rfl⟩
        · ext ⟨y, hy⟩
          change -z • (g : V ≃ₗ[ℂ] V).symm (-z⁻¹ • (restrictOnMaxGen T z⁻¹ ⟨y, hy⟩ : V)) = y
          rw [coe_restrictOnMaxGen_apply, map_smul, hsymm_T, smul_smul, neg_mul_neg,
            mul_inv_cancel₀ hz0, one_smul]
        · ext ⟨y, hy⟩
          change -z⁻¹ • (restrictOnMaxGen T z⁻¹ (⟨-z • (g : V ≃ₗ[ℂ] V).symm y, _⟩) : V) = y
          rw [coe_restrictOnMaxGen_apply, map_smul, hT_symm, smul_smul, neg_mul_neg,
            inv_mul_cancel₀ hz0, one_smul]
      have hcomm_U : Commute (-z • TwInv) Nw := by
        ext ⟨y, hy⟩; rw [mul_apply_eq_comp, mul_apply_eq_comp]
        change -z • (g : V ≃ₗ[ℂ] V).symm (Nw ⟨y, hy⟩ : V) = (Nw (-z • TwInv ⟨y, hy⟩) : V)
        rw [hNw_val, hNw_val]; change -z • (g : V ≃ₗ[ℂ] V).symm (T y - z⁻¹ • y) =
          T (-z • (g : V ≃ₗ[ℂ] V).symm y) - z⁻¹ • (-z • (g : V ≃ₗ[ℂ] V).symm y)
        rw [map_sub, map_smul, map_smul, hsymm_T, hT_symm, smul_sub, smul_smul, smul_smul, neg_mul,
          mul_neg, mul_inv_cancel₀ hz0, inv_mul_cancel₀ hz0, neg_one_smul, sub_neg_eq_add, neg_smul,
          add_comm]
      have hdual (k : ℕ) : Sw.dualMap ^ k = (Sw ^ k).dualMap := by
        induction k with
        | zero => ext φ y; rfl
        | succ k ih => rw [pow_succ', pow_succ, ih]; ext φ y; rfl
      have hfin_ker (k : ℕ) :
          Module.finrank ℂ (LinearMap.ker (Nz ^ k)) =
            Module.finrank ℂ (LinearMap.ker (Nw ^ k)) := by
        have hpow : eP.conj (Nz ^ k) = (eP.conj Nz) ^ k := map_pow (eP.conjAlgEquiv ℂ) Nz k
        have hker_conj : LinearMap.ker (Nz ^ k) ≃ₗ[ℂ] LinearMap.ker (eP.conj (Nz ^ k)) :=
          { toFun := fun ⟨x, hx⟩ => ⟨eP x, by
              rw [LinearMap.mem_ker, LinearEquiv.conj_apply_apply, eP.symm_apply_apply,
                LinearMap.mem_ker.mp hx, map_zero]⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
            invFun := fun ⟨φ, hφ⟩ => ⟨eP.symm φ, by
              rw [LinearMap.mem_ker]; have h0 := LinearMap.mem_ker.mp hφ
              rw [LinearEquiv.conj_apply_apply] at h0; exact eP.map_eq_zero_iff.mp h0⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (eP.symm_apply_apply x)
            right_inv := fun ⟨φ, _⟩ => Subtype.ext (eP.apply_symm_apply φ) }
        have h3 : LinearMap.ker (Sw ^ k) = LinearMap.ker (Nw ^ k) := by
          obtain ⟨u, hu⟩ := hUnit.pow k; rw [hNw_eq, hcomm_U.mul_pow, ← hu]
          ext y; simp only [LinearMap.mem_ker]; refine ⟨fun hy => ?_, fun hy => by
            rw [mul_apply_eq_comp, hy, map_zero]⟩
          have := congrArg (fun v => (↑u⁻¹ : Module.End ℂ Vw) v) hy
          rwa [map_zero, ← mul_apply_eq_comp, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_mul] at this
        rw [hker_conj.finrank_eq, hpow, hNz_Sw, hdual, LinearMap.finrank_ker_dualMap, h3]
      rw [dualJordanPartsOn_def, dualJordanPartsOn_def]
      exact partition_conjugate_parts_congr _ _
        ((Module.End.jordanPartition_parts_eq_iff Nz Nw (isNilpotent_nilpotentPartOnMaxGen T z)
          (isNilpotent_nilpotentPartOnMaxGen T z⁻¹)).mpr hfin_ker)
  · by_cases hzinv : z⁻¹ ∈ eigFinset T
    · have ⟨_, hzinv2⟩ := eigFinset_isometry_nonzero_and_inv hB g hzinv
      rw [inv_inv] at hzinv2; exact (hz hzinv2).elim
    · rw [dualJordanPartsOn_eq_zero_of_not_mem_eigFinset T hz,
        dualJordanPartsOn_eq_zero_of_not_mem_eigFinset T hzinv]

/-- Helper: partition of `eigFinset T` into `{1}`, `{-1}`, `posHalf`, and `posHalf.image (·⁻¹)`. -/
private theorem eigFinset_decomp {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (g : B.isometryGroup) :
    let T := (g : V ≃ₗ[ℂ] V).toLinearMap
    let posHalf := (eigFinset T).filter isPosHalfEig
    (1 ∉ posHalf ∧ -1 ∉ posHalf ∧ Disjoint posHalf (posHalf.image (·⁻¹ : ℂ → ℂ))) ∧
      (∀ z ∈ eigFinset T, z = 1 ∨ z = -1 ∨ z ∈ posHalf ∨ z ∈ posHalf.image (·⁻¹ : ℂ → ℂ)) := by
  set T := (g : V ≃ₗ[ℂ] V).toLinearMap; set posHalf := (eigFinset T).filter isPosHalfEig
  have h1 : (1 : ℂ) ∉ posHalf := by simp [posHalf, isPosHalfEig]
  have hm1 : (-1 : ℂ) ∉ posHalf := by simp [posHalf, isPosHalfEig]
  have hdisj : Disjoint posHalf (posHalf.image (·⁻¹ : ℂ → ℂ)) := by
    rw [Finset.disjoint_left]; intro z hz hzim
    rw [Finset.mem_filter] at hz; obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hzim
    rw [Finset.mem_filter] at hw
    have hw0 := (eigFinset_isometry_nonzero_and_inv hB g hw.1).1
    have hw1 : w ≠ 1 := fun h => h1 (h ▸ Finset.mem_filter.mpr hw)
    have hwm1 : w ≠ -1 := fun h => hm1 (h ▸ Finset.mem_filter.mpr hw)
    exact ((isPosHalfEig_inv_iff hw0 hw1 hwm1).1.mp hw.2) (hwz ▸ hz.2)
  refine ⟨⟨h1, hm1, hdisj⟩, fun z hz => ?_⟩
  by_cases hz1 : z = 1
  · exact Or.inl hz1
  · by_cases hzm1 : z = -1
    · exact Or.inr (Or.inl hzm1)
    · have ⟨hz0, hzinv⟩ := eigFinset_isometry_nonzero_and_inv hB g hz
      by_cases hpos : isPosHalfEig z
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hz, hpos⟩)))
      · refine Or.inr (Or.inr (Or.inr (Finset.mem_image.mpr ⟨z⁻¹, ?_, inv_inv z⟩)))
        exact Finset.mem_filter.mpr ⟨hzinv,
          not_not.mp ((isPosHalfEig_inv_iff hz0 hz1 hzm1).1.not.mp hpos)⟩

/-- Helper: sum of `dualJordanPartsOn` over `eigFinset T` equals `p1 + pm1 + 2 * mParts`. -/
private theorem endDualJordanPartition_parts_isometry_decomp {B : LinearMap.BilinForm ℂ V}
    (hB : B.Nondegenerate) (hrefl : B.IsRefl) (g : B.isometryGroup) :
    let T := (g : V ≃ₗ[ℂ] V).toLinearMap
    let mParts := ∑ z ∈ (eigFinset T).filter isPosHalfEig, dualJordanPartsOn T z
    (endDualJordanPartition T).parts =
      dualJordanPartsOn T 1 + dualJordanPartsOn T (-1) + mParts + mParts := by
  dsimp only; set T := (g : V ≃ₗ[ℂ] V).toLinearMap
  set posHalf := (eigFinset T).filter isPosHalfEig; set negHalf := posHalf.image (·⁻¹ : ℂ → ℂ)
  obtain ⟨⟨h1, hm1, hdisj⟩, hcov⟩ := eigFinset_decomp hB g
  have hS_sub : eigFinset T ⊆ ({1, -1} : Finset ℂ) ∪ (posHalf ∪ negHalf) := fun z hz => by
    rcases hcov z hz with rfl | rfl | hp | hn
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hp)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hn)
  have hdisj1 : Disjoint ({1, -1} : Finset ℂ) (posHalf ∪ negHalf) := by
    rw [Finset.disjoint_left]; intro z hz hzu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp only [Finset.mem_union, negHalf, Finset.mem_image] at hzu
    · rcases hzu with h | ⟨w, hw, hw1⟩
      · exact h1 h
      · exact h1 ((by simpa using congrArg (·⁻¹) hw1 : w = 1) ▸ hw)
    · rcases hzu with h | ⟨w, hw, hwm1⟩
      · exact hm1 h
      · exact hm1 ((by simpa using congrArg (·⁻¹) hwm1 : w = -1) ▸ hw)
  have hneg_eq : ∑ z ∈ negHalf, dualJordanPartsOn T z = ∑ z ∈ posHalf, dualJordanPartsOn T z := by
    rw [Finset.sum_image (fun _ _ _ _ hab => inv_injective hab)]
    exact Finset.sum_congr rfl fun z _ => (dualJordanPartsOn_inv_eq hB hrefl g z).symm
  rw [endDualJordanPartition_parts, Finset.sum_subset hS_sub (fun z _ hz =>
      dualJordanPartsOn_eq_zero_of_not_mem_eigFinset T hz),
    Finset.sum_union hdisj1, Finset.sum_pair (by norm_num : (1 : ℂ) ≠ -1),
    Finset.sum_union hdisj, hneg_eq]; abel

/-- Helper: unnormalized raw `QuadColumn` attached to `(B, g)` before swapping `+1` and `-1`. -/
private noncomputable def quadColumnRaw {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (hrefl : B.IsRefl) (g : B.isometryGroup) : QuadColumn (Module.finrank ℂ V) :=
  let T := (g : V ≃ₗ[ℂ] V).toLinearMap
  { eParts := dualJordanPartsOn T 1
    fParts := dualJordanPartsOn T (-1)
    mParts := ∑ z ∈ (eigFinset T).filter isPosHalfEig, dualJordanPartsOn T z
    e_pos := fun _ hx => dualJordanPartsOn_pos T 1 hx
    f_pos := fun _ hx => dualJordanPartsOn_pos T (-1) hx
    m_pos := fun _ hx => by
      obtain ⟨z, _, hz⟩ := mem_finset_sum_multiset.mp hx; exact dualJordanPartsOn_pos T z hz
    sum_eq := by
      have h := congrArg Multiset.sum (endDualJordanPartition_parts_isometry_decomp hB hrefl g)
      rw [Nat.Partition.parts_sum] at h; simp only [Multiset.sum_add] at h; linarith }

/-- Canonical `QuadColumn` attached to a nondegenerate $\varepsilon$-symmetric form `B` and an
isometry `g ∈ B.isometryGroup`, with normalized tie-break between `+1` and `-1`. -/
noncomputable def quadColumnOfIsometry {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (hrefl : B.IsRefl) (g : B.isometryGroup) : QuadColumn (Module.finrank ℂ V) :=
  let raw := quadColumnRaw hB hrefl g
  if raw.f0 ≤ raw.e0 then raw else raw.swapEF

/-- The canonical `quadColumnOfIsometry` always satisfies `IsNormalized`. -/
theorem quadColumnOfIsometry_isNormalized {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (hrefl : B.IsRefl) (g : B.isometryGroup) :
    (quadColumnOfIsometry hB hrefl g).IsNormalized := by
  rw [QuadColumn.isNormalized_iff]; dsimp only [quadColumnOfIsometry]
  split_ifs with h
  · exact h
  · rw [QuadColumn.e0_def, QuadColumn.f0_def, QuadColumn.swapEF_eParts, QuadColumn.swapEF_fParts,
      ← QuadColumn.e0_def, ← QuadColumn.f0_def]
    exact le_of_not_ge h

/-- Forgetting the labels of `quadColumnOfIsometry` recovers `endDualJordanPartition`. -/
theorem quadColumnOfIsometry_toPartition {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (hrefl : B.IsRefl) (g : B.isometryGroup) :
    (quadColumnOfIsometry hB hrefl g).toPartition =
      endDualJordanPartition (g : V ≃ₗ[ℂ] V).toLinearMap := by
  apply Nat.Partition.ext; dsimp only [quadColumnOfIsometry]
  split_ifs <;> simp only [QuadColumn.swapEF_toPartition, QuadColumn.toPartition_parts] <;>
    exact (endDualJordanPartition_parts_isometry_decomp hB hrefl g).symm

/-- Conjugacy invariance of `quadColumnOfIsometry` under conjugation in `B.isometryGroup`. -/
theorem quadColumnOfIsometry_conj {B : LinearMap.BilinForm ℂ V} (hB : B.Nondegenerate)
    (hrefl : B.IsRefl) (g h : B.isometryGroup) :
    quadColumnOfIsometry hB hrefl (h * g * h⁻¹) = quadColumnOfIsometry hB hrefl g := by
  set T : Module.End ℂ V := (g : V ≃ₗ[ℂ] V).toLinearMap
  set T' : Module.End ℂ V := ((h * g * h⁻¹ : B.isometryGroup) : V ≃ₗ[ℂ] V).toLinearMap
  have hconj : T' = (h : V ≃ₗ[ℂ] V).conj T := by ext x; rfl
  have hd (z : ℂ) : dualJordanPartsOn T' z = dualJordanPartsOn T z := by
    rw [hconj, dualJordanPartsOn_conj]
  have hraw : quadColumnRaw hB hrefl (h * g * h⁻¹) = quadColumnRaw hB hrefl g := by
    ext1
    · exact hd 1
    · exact hd (-1)
    · change ∑ z ∈ (eigFinset T').filter isPosHalfEig, dualJordanPartsOn T' z =
        ∑ z ∈ (eigFinset T).filter isPosHalfEig, dualJordanPartsOn T z
      rw [hconj, eigFinset_conj]; exact Finset.sum_congr rfl fun z _ => dualJordanPartsOn_conj _ _ _
  exact congrArg (fun c : QuadColumn (Module.finrank ℂ V) => if c.f0 ≤ c.e0 then c else c.swapEF)
    hraw

/-- Helper: `bilinSkewCentralizer` dimension on `V_1` and `V_{-1}` via `invCayleyTransform`. -/
private theorem two_mul_finrank_bilinSkewCentralizer_unital {ε : ℤˣ}
    (B : LinearMap.BilinForm ℂ V)
    (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) (g : B.isometryGroup) (sgn : ℂ)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hBμ : (B.restrict
      (Module.End.maxGenEigenspace (g : V ≃ₗ[ℂ] V).toLinearMap sgn)).Nondegenerate) :
    let T : Module.End ℂ V := (g : V ≃ₗ[ℂ] V).toLinearMap
    let Vμ := T.maxGenEigenspace sgn
    2 * (Module.finrank ℂ (bilinSkewCentralizer (B.restrict Vμ) (restrictOnMaxGen T sgn)) : ℤ) =
      (((dualJordanPartsOn T sgn).map (fun x : ℕ => x ^ 2)).sum : ℤ) -
        (ε : ℤ) * multisetAltSum (dualJordanPartsOn T sgn) := by
  set T : Module.End ℂ V := (g : V ≃ₗ[ℂ] V).toLinearMap
  set Vμ := T.maxGenEigenspace sgn; set Bμ := B.restrict Vμ
  set Uμ : Module.End ℂ Vμ := sgn • restrictOnMaxGen T sgn
  have hUμ_iso : ∀ x y : Vμ, Bμ (Uμ x) (Uμ y) = Bμ x y := fun x y => by
    change B (sgn • (restrictOnMaxGen T sgn x : V)) (sgn • (restrictOnMaxGen T sgn y : V)) =
      B x.1 y.1
    rw [coe_restrictOnMaxGen_apply, coe_restrictOnMaxGen_apply, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, (LinearMap.BilinForm.mem_isometryGroup.mp g.2).apply x.1 y.1]
    rcases hsgn with rfl | rfl <;> ring
  have heq : Uμ - 1 = sgn • nilpotentPartOnMaxGen T sgn := by
    rw [nilpotentPartOnMaxGen_eq_sub, smul_sub, smul_smul]; rcases hsgn with rfl | rfl <;> simp [Uμ]
  have hUμ_sub_one_nil : IsNilpotent (Uμ - 1) := by
    rw [heq]; exact Commute.isNilpotent_mul_left (Algebra.commute_algebraMap_left sgn _)
      (isNilpotent_nilpotentPartOnMaxGen T sgn)
  have hUμ_unit : IsUnit (1 + Uμ) :=
    Module.End.isUnit_one_add_of_isNilpotent_sub_one hUμ_sub_one_nil
  set Nμ : Module.End ℂ Vμ := Module.End.invCayleyTransform Uμ hUμ_unit
  have hNμ_nil : IsNilpotent Nμ :=
    Module.End.isNilpotent_invCayleyTransform_of_isNilpotent_sub_one hUμ_sub_one_nil hUμ_unit
  have hNμ_skew : Nμ ∈ Bμ.skewAdjointSubmodule := (mem_skewAdjointSubmodule_iff Bμ Nμ).mpr <|
    (Module.End.forall_bilin_eq_iff_invCayleyTransform_skewAdjoint Bμ Uμ hUμ_unit).mp hUμ_iso
  have hc_unit := Module.End.isUnit_one_sub_invCayleyTransform Uμ hUμ_unit
  have hcent_eq : bilinSkewCentralizer Bμ (restrictOnMaxGen T sgn) =
      bilinSkewCentralizer Bμ Nμ := by
    ext X; simp only [mem_bilinSkewCentralizer_iff]
    have hc2 : Uμ * X = X * Uμ ↔ Nμ * X = X * Nμ := by
      have hcomm := Module.End.commute_cayleyTransform_iff (f := Nμ) (g := X) hc_unit
      rw [Module.End.cayleyTransform_invCayleyTransform Uμ hUμ_unit hc_unit] at hcomm
      exact hcomm
    refine and_congr_right fun _ => Iff.trans ?_ hc2
    rcases hsgn with rfl | rfl
    · simp only [Uμ, one_smul]
    · simp only [Uμ, neg_one_smul, neg_mul, mul_neg, neg_inj]
  have hconj_parts : (Nμ.jordanPartition hNμ_nil).conjugate.parts = dualJordanPartsOn T sgn := by
    rw [dualJordanPartsOn_def]
    refine partition_conjugate_parts_congr _ _
      ((Module.End.jordanPartition_parts_eq_iff _ _ _ _).mpr fun k => ?_)
    have hker1 := Module.End.ker_cayleyTransform_sub_one_pow Nμ hc_unit k
    rw [Module.End.cayleyTransform_invCayleyTransform Uμ hUμ_unit hc_unit] at hker1
    have hker2 : LinearMap.ker ((Uμ - 1) ^ k) =
        LinearMap.ker ((nilpotentPartOnMaxGen T sgn) ^ k) := by
      rw [heq, smul_pow]; ext x; simp only [LinearMap.mem_ker, LinearMap.smul_apply]
      exact smul_eq_zero_iff_right (pow_ne_zero k (by rcases hsgn with rfl | rfl <;> norm_num))
    rw [← hker1, hker2]
  have hkp := two_mul_finrank_bilinSkewCentralizer_nilpotent Bμ hBμ (fun x y => hsym x.1 y.1)
    hNμ_skew hNμ_nil
  rw [← hcent_eq, sumSqParts_def, hconj_parts] at hkp; exact hkp

/-- **Classical Lie algebra centralizer dimension**: for a nondegenerate $\varepsilon$-symmetric
bilinear form $B$ on a finite-dimensional complex vector space $V$ and any isometry
$g \in B.\mathrm{isometryGroup}$, letting
`col := quadColumnOfIsometry hB (bilin_isRefl_of_epsSymm hsym) g`,
twice the Lie algebra centralizer dimension equals
`sumSqParts col.toPartition - ε * (multisetAltSum col.eParts + multisetAltSum col.fParts)`. -/
theorem two_mul_finrank_isometryLieCentralizer {ε : ℤˣ} (B : LinearMap.BilinForm ℂ V)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) (g : B.isometryGroup) :
    let col := quadColumnOfIsometry hB (bilin_isRefl_of_epsSymm hsym) g
    2 * (Module.finrank ℂ (isometryLieCentralizer B g) : ℤ) =
      (sumSqParts col.toPartition : ℤ) -
        (ε : ℤ) * (multisetAltSum col.eParts + multisetAltSum col.fParts) := by
  classical
  have hrefl : B.IsRefl := bilin_isRefl_of_epsSymm hsym; have : B.IsPerfPair := hB.isPerfPair
  set T : Module.End ℂ V := (g : V ≃ₗ[ℂ] V).toLinearMap
  have hT_iso : TauCeti.BilinForm.IsIsometry B T := LinearMap.BilinForm.mem_isometryGroup.mp g.2
  set Tinv : Module.End ℂ V := (g : V ≃ₗ[ℂ] V).symm.toLinearMap
  have hTTinv : T * Tinv = 1 := LinearMap.ext fun x => (g : V ≃ₗ[ℂ] V).apply_symm_apply x
  have hTinvT : Tinv * T = 1 := LinearMap.ext fun x => (g : V ≃ₗ[ℂ] V).symm_apply_apply x
  have hTinv_adj : B.leftAdjoint Tinv = T := by
    rw [eq_comm, LinearMap.BilinForm.eq_leftAdjoint_iff]; intro x y
    have h1 := hT_iso.apply x (Tinv y)
    rwa [show T (Tinv y) = y from (g : V ≃ₗ[ℂ] V).apply_symm_apply y] at h1
  have hstab : ∀ X ∈ (Subalgebra.centralizer ℂ {T}).toSubmodule,
      (-B.leftAdjoint) X ∈ (Subalgebra.centralizer ℂ {T}).toSubmodule := by
    intro X hX f hf; rw [Set.mem_singleton_iff] at hf; rw [hf]
    have hXinv : Tinv * X = X * Tinv := calc
      Tinv * X = Tinv * (X * (T * Tinv)) := by rw [hTTinv, mul_one]
      _ = (Tinv * T) * X * Tinv := by rw [← mul_assoc X, ← hX T rfl]; simp only [mul_assoc]
      _ = X * Tinv := by rw [hTinvT, one_mul]
    have h1 := congrArg B.leftAdjoint hXinv
    rw [B.leftAdjoint_mul, B.leftAdjoint_mul, hTinv_adj] at h1
    simp only [LinearMap.neg_apply, mul_neg, neg_mul, h1]
  have htr_main := two_mul_finrank_bilinSkewCentralizer_eq_trace B hsym T hstab
  let τ : Module.End ℂ (Subalgebra.centralizer ℂ {T}) := (-B.leftAdjoint).restrict hstab
  let eC := centralizerPiEquiv T
  let F : Module.End ℂ (∀ ν : eigFinset T, Subalgebra.centralizer ℂ {restrictOnMaxGen T ν.1}) :=
    eC.conj τ
  let M (ν : eigFinset T) : Type _ := Subalgebra.centralizer ℂ {restrictOnMaxGen T ν.1}
  let D (μ : eigFinset T) : Module.End ℂ (M μ) :=
    LinearMap.proj μ ∘ₗ F ∘ₗ LinearMap.single ℂ M μ
  have hsymm_single (μ ν : eigFinset T) (A : M μ) (y : T.maxGenEigenspace ν.1) :
      ((eC.symm (Pi.single μ A)).1 y : V) = ((Pi.single (M := M) μ A ν).1 y : V) := by
    rw [← coe_centralizerPiEquiv_apply T (eC.symm (Pi.single μ A)) ν y, eC.apply_symm_apply]
  have hD_apply (μ : eigFinset T) (A : M μ) (x : T.maxGenEigenspace μ.1) :
      ((D μ A).1 x : V) = (-B.leftAdjoint (eC.symm (Pi.single μ A)).1) x := by
    change ((eC (τ (eC.symm (Pi.single μ A))) μ).1 x : V) = _
    rw [coe_centralizerPiEquiv_apply]; rfl
  have htr_D (μ : eigFinset T) :
      LinearMap.trace ℂ _ (D μ) =
        if μ.1 = 1 ∨ μ.1 = -1 then -(ε : ℂ) * (multisetAltSum (dualJordanPartsOn T μ.1) : ℂ)
        else 0 := by
    split_ifs with hμ
    · have hBμ : (B.restrict (T.maxGenEigenspace μ.1)).Nondegenerate :=
        restrict_nondegenerate_of_horth hB hrefl T (T.maxGenEigenspace μ.1) fun w _ =>
          if hw : w = μ.1 then Or.inr (hw ▸ le_rfl)
          else Or.inl (maxGenEigenspace_orthogonal_of_isometry hT_iso fun h => hw <| by
            rcases hμ with h1 | h1 <;> rw [h1] at h ⊢
            · linear_combination h
            · linear_combination -h)
      have : (B.restrict (T.maxGenEigenspace μ.1)).IsPerfPair := hBμ.isPerfPair
      have hD_adj (A : M μ) : (D μ A).1 = -(B.restrict (T.maxGenEigenspace μ.1)).leftAdjoint A.1 :=
        by
        rw [eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero,
          LinearMap.BilinForm.eq_leftAdjoint_iff]
        intro x y; change B (-(D μ A).1 x) y = B x (A.1 y)
        rw [LinearMap.BilinForm.neg_left, hD_apply, LinearMap.neg_apply,
          LinearMap.BilinForm.neg_left, neg_neg, LinearMap.BilinForm.apply_leftAdjoint_left]
        have hX := hsymm_single μ μ A y; simp only [Pi.single_eq_same] at hX; rw [hX]
      have hstabμ : ∀ A ∈ (Subalgebra.centralizer ℂ {restrictOnMaxGen T μ.1}).toSubmodule,
          (-(B.restrict (T.maxGenEigenspace μ.1)).leftAdjoint) A ∈
            (Subalgebra.centralizer ℂ {restrictOnMaxGen T μ.1}).toSubmodule :=
        fun A hA => by
          change -(B.restrict (T.maxGenEigenspace μ.1)).leftAdjoint A ∈
            Subalgebra.centralizer ℂ {restrictOnMaxGen T μ.1}
          rw [← hD_adj ⟨A, hA⟩]; exact (D μ ⟨A, hA⟩).2
      have hDeq : D μ = (-(B.restrict (T.maxGenEigenspace μ.1)).leftAdjoint).restrict hstabμ :=
        LinearMap.ext fun A => Subtype.ext (hD_adj A)
      have htrμ := two_mul_finrank_bilinSkewCentralizer_eq_trace
        (B.restrict (T.maxGenEigenspace μ.1)) (fun x y => hsym x.1 y.1) (restrictOnMaxGen T μ.1)
        hstabμ
      have hunC := congrArg (Int.cast (R := ℂ))
        ((two_mul_finrank_bilinSkewCentralizer_unital B hsym g μ.1 hμ hBμ).trans (by
          rw [← finrank_centralizer_restrictOnMaxGen T μ.1]))
      rw [hDeq]; push_cast at hunC
      change LinearMap.trace ℂ
        (Subalgebra.centralizer ℂ {restrictOnMaxGen T μ.1}).toSubmodule _ = _
      linear_combination -htrμ + hunC
    · have hsq : μ.1 * μ.1 ≠ 1 := fun h => by
        rcases mul_eq_zero.mp (by linear_combination h : (μ.1 - 1) * (μ.1 + 1) = 0) with h1 | h1
        · exact hμ (Or.inl (sub_eq_zero.mp h1))
        · exact hμ (Or.inr (eq_neg_of_add_eq_zero_left h1))
      have hD0 : D μ = 0 := by
        ext A x; refine hB.1 _ (bilin_eq_zero_of_forall_eigFinset T _ fun w hw y hy => ?_)
        rw [hD_apply, LinearMap.neg_apply, LinearMap.BilinForm.neg_left,
          LinearMap.BilinForm.apply_leftAdjoint_left]
        have hX := hsymm_single μ ⟨w, hw⟩ A ⟨y, hy⟩
        by_cases hwm : (⟨w, hw⟩ : eigFinset T) = μ
        · subst hwm
          have hmem : (eC.symm (Pi.single ⟨w, hw⟩ A)).1 y ∈ T.maxGenEigenspace w := by
            rw [hX]; simp only [Pi.single_eq_same]; exact (A.1 ⟨y, hy⟩).2
          rw [maxGenEigenspace_orthogonal_of_isometry hT_iso hsq x.1 x.2 _ hmem, neg_zero]
        · rw [hX, Pi.single_eq_of_ne hwm]; simp
      rw [hD0, map_zero]
  have htr_τ : LinearMap.trace ℂ _ τ =
      -(ε : ℂ) * ((multisetAltSum (dualJordanPartsOn T 1) +
        multisetAltSum (dualJordanPartsOn T (-1)) : ℤ) : ℂ) := by
    rw [show LinearMap.trace ℂ _ τ = ∑ μ : eigFinset T, LinearMap.trace ℂ _ (D μ) by
      rw [← trace_conj_eq eC.symm τ]; exact trace_pi_eq_sum F]
    simp_rw [htr_D]
    let fz (z : ℂ) : ℂ :=
      if z = 1 ∨ z = -1 then -(ε : ℂ) * (multisetAltSum (dualJordanPartsOn T z) : ℂ) else 0
    rw [Finset.sum_coe_sort (eigFinset T) fz,
      Finset.sum_subset (Finset.subset_union_left (s₂ := ({1, -1} : Finset ℂ))) (fun z _ hz => by
        simp only [fz, dualJordanPartsOn_eq_zero_of_not_mem_eigFinset T hz, multisetAltSum_zero,
          Int.cast_zero, mul_zero, ite_self]),
      ← Finset.sum_subset Finset.subset_union_right (fun z _ hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz; simp [fz, hz.1, hz.2]),
      Finset.sum_pair (by norm_num : (1 : ℂ) ≠ -1)]
    simp only [fz, true_or, or_true, ↓reduceIte]; push_cast; ring
  have halt : multisetAltSum (quadColumnOfIsometry hB hrefl g).eParts +
        multisetAltSum (quadColumnOfIsometry hB hrefl g).fParts =
      multisetAltSum (dualJordanPartsOn T 1) + multisetAltSum (dualJordanPartsOn T (-1)) := by
    dsimp only [quadColumnOfIsometry]
    split_ifs <;> simp only [QuadColumn.swapEF_eParts, QuadColumn.swapEF_fParts, quadColumnRaw] <;>
      ring
  dsimp only; rw [quadColumnOfIsometry_toPartition hB hrefl g, halt]
  change 2 * (Module.finrank ℂ (isometryLieCentralizer B g) : ℂ) =
    (Module.finrank ℂ (Subalgebra.centralizer ℂ {T}) : ℂ) + LinearMap.trace ℂ _ τ at htr_main
  rw [finrank_centralizer_eq_sumSqParts_endDualJordanPartition T, htr_τ] at htr_main
  exact Int.cast_injective (α := ℂ) (by push_cast at htr_main ⊢; linear_combination htr_main)

/-- **Conjugacy-class (orbit) dimension formula for $G_\varepsilon$**: twice the codimension
$\dim \mathfrak{g}(B) - \dim \mathfrak{z}_{\mathfrak{g}(B)}(g)$ equals
$r^2 - \sum_j (\lambda^j)^2 - \varepsilon (r - \sum_j (-1)^j e^j - \sum_j (-1)^j f^j)$. -/
theorem two_mul_isometryOrbitDim {ε : ℤˣ} (B : LinearMap.BilinForm ℂ V)
    (hB : B.Nondegenerate) (hsym : ∀ x y, B y x = (ε : ℂ) * B x y) (g : B.isometryGroup) :
    let r := Module.finrank ℂ V
    let col := quadColumnOfIsometry hB (bilin_isRefl_of_epsSymm hsym) g
    2 * ((Module.finrank ℂ B.skewAdjointSubmodule : ℤ) -
        (Module.finrank ℂ (isometryLieCentralizer B g) : ℤ)) =
      (r : ℤ) ^ 2 - (sumSqParts col.toPartition : ℤ) -
        (ε : ℤ) * ((r : ℤ) - multisetAltSum col.eParts - multisetAltSum col.fParts) := by
  have hG := two_mul_finrank_skewAdjointSubmodule B hB hsym
  have hZ := two_mul_finrank_isometryLieCentralizer B hB hsym g
  dsimp only at hZ ⊢; linarith

end FiniteDimIsometry

end IsometryCentralizer

end Papers.arxiv_2602_16877
