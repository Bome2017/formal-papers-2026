module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy M. Dover, "Nests and nest
   accessories", arXiv:2610.05514, https://arxiv.org/abs/2610.05514. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.CircleGeometry.MiquelianPlane

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Orr's Circle Parametrization and Intersection Discriminant in $M(q)$

Formalization of Orr's parametric representation of circles $C(\lambda, a, b)$ in the Miquelian
inversive plane $M(q)$, the associated $2 \times 2$ matrix $M_C$, and the intersection discriminant
$\Delta(C, D)$ (Section 2) from:
- **Title**: Nests and nest accessories
- **Authors**: Jeremy M. Dover
- **arXiv**: `arXiv:2610.05514`
- **License**: CC BY 4.0 (<http://creativecommons.org/licenses/by/4.0/>)

## Main definitions and results

* `Papers.arxiv_2610_05514.orrCircleSet`, `Papers.arxiv_2610_05514.orrCircle`: Orr's
  circle $C(\lambda, a, b)$ ($\lambda \in K$, $a, b \in F = \mathrm{Fix}(\sigma)$,
  $\lambda \sigma(\lambda) + a b \neq 0$), containing $\infty$ iff $b = 0$ and $x \in K$ iff
  $x = \frac{\lambda \sigma(x) + a}{b \sigma(x) - \sigma(\lambda)}$.
* `Papers.arxiv_2610_05514.orrMatrix`, `Papers.arxiv_2610_05514.orrDiscriminant`: the
  associated $2 \times 2$ matrix $M_C = \bigl(\begin{smallmatrix} \lambda & a \\
  b & -\sigma(\lambda) \end{smallmatrix}\bigr)$ and Orr's intersection discriminant
  $\Delta(C, D) = \frac{1}{4}(|M_C + M_D| - |M_C| - |M_D|)^2 - |M_C||M_D|$.
* `Papers.arxiv_2610_05514.orrDiscriminant_trichotomy`: for odd $q$ and distinct circles
  $C = C(\lambda_1, a_1, b_1)$ and $D = C(\lambda_2, a_2, b_2)$, $|C \cap D|$ is $0$, $1$, or $2$
  according as $\Delta(C, D)$ is a nonzero square, $0$, or a nonsquare in $F$.
-/

@[expose] public section

open scoped OnePoint MatrixGroups

namespace Papers.arxiv_2610_05514

section OrrParametrization

variable {K : Type*} [Field K]

/-- Point set of Orr's circle $C(\lambda, a, b)$ in `OnePoint K` ($\lambda \in K$,
$a, b \in F = \mathrm{Fix}(\sigma)$): contains $\infty$ iff $b = 0$, and contains $x \in K$ iff
$b x \sigma(x) - \sigma(\lambda) x - \lambda \sigma(x) - a = 0$ (Section 2). -/
def orrCircleSet (σ : K ≃+* K) (lam : K) (a b : CircleGeometry.miquelianSubfield σ) :
    Set (OnePoint K) :=
  { z | match z with
    | ∞ => b = 0
    | (x : K) => (b : K) * x * σ x - σ lam * x - lam * σ x - (a : K) = 0 }

@[simp, grind =] lemma infty_mem_orrCircleSet_iff (σ : K ≃+* K) (lam : K)
    (a b : CircleGeometry.miquelianSubfield σ) :
    ∞ ∈ orrCircleSet σ lam a b ↔ b = 0 := Iff.rfl

@[simp, grind =] lemma coe_mem_orrCircleSet_iff (σ : K ≃+* K) (lam : K)
    (a b : CircleGeometry.miquelianSubfield σ) (x : K) :
    (x : OnePoint K) ∈ orrCircleSet σ lam a b ↔
      (b : K) * x * σ x - σ lam * x - lam * σ x - (a : K) = 0 := Iff.rfl

/-- Equivalence between the polynomial equation defining `orrCircleSet` and the fractional-linear
fixed-point equation $x = \frac{\lambda \sigma(x) + a}{b \sigma(x) - \sigma(\lambda)}$ whenever
$\lambda \sigma(\lambda) + a b \neq 0$ (Section 2). -/
theorem coe_mem_orrCircleSet_iff_div {σ : K ≃+* K} {lam : K}
    {a b : CircleGeometry.miquelianSubfield σ}
    (hd : lam * σ lam + (a : K) * (b : K) ≠ 0) (x : K) :
    (x : OnePoint K) ∈ orrCircleSet σ lam a b ↔
      (b : K) * σ x - σ lam ≠ 0 ∧ (lam * σ x + (a : K)) / ((b : K) * σ x - σ lam) = x := by
  rw [coe_mem_orrCircleSet_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hden, hdiv⟩ ↦ ?_⟩
  · have hden : (b : K) * σ x - σ lam ≠ 0 := by
      intro h0
      have hnum : lam * σ x + (a : K) = 0 := by
        linear_combination x * h0 - h
      apply hd
      linear_combination (b : K) * hnum - lam * h0
    refine ⟨hden, ?_⟩
    rw [div_eq_iff hden]
    linear_combination -h
  · have hmul : lam * σ x + (a : K) = x * ((b : K) * σ x - σ lam) := (div_eq_iff hden).mp hdiv
    linear_combination -hmul

/-- Scaling of `orrCircleSet` under $z \mapsto d z$ ($d \in K^\times$) (Proposition 6.1). -/
theorem image_mul_orrCircleSet {σ : K ≃+* K}
    {d : K} (hd0 : d ≠ 0) (lam : K) (a b : CircleGeometry.miquelianSubfield σ)
    {lam' : K} {a' b' : CircleGeometry.miquelianSubfield σ}
    (hlam : lam' = d * lam) (ha : (a' : K) = d * σ d * (a : K))
    (hb : b' = b) :
    (CircleGeometry.pglToPermHom K (CircleGeometry.affPGL (Units.mk0 d hd0) 0)) ''
      orrCircleSet σ lam a b = orrCircleSet σ lam' a' b' := by
  have hσd : σ d ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hd0
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases w with
    | infty =>
      rw [CircleGeometry.affPGL_smul_infty]
      rw [infty_mem_orrCircleSet_iff] at hw ⊢
      subst hb; exact hw
    | coe x =>
      rw [CircleGeometry.affPGL_smul_coe]
      rw [coe_mem_orrCircleSet_iff] at hw ⊢
      simp only [Units.val_mk0, add_zero, map_mul, hlam, ha, hb]
      have hscale : (b : K) * (d * x) * (σ d * σ x) - σ d * σ lam * (d * x) -
          d * lam * (σ d * σ x) - d * σ d * (a : K) =
          (d * σ d) * ((b : K) * x * σ x - σ lam * x - lam * σ x - (a : K)) := by ring
      rw [hscale, hw, mul_zero]
  · intro hz
    cases z with
    | infty =>
      rw [infty_mem_orrCircleSet_iff] at hz
      refine ⟨∞, ?_, CircleGeometry.affPGL_smul_infty _ _⟩
      rw [infty_mem_orrCircleSet_iff]
      subst hb; exact hz
    | coe y =>
      rw [coe_mem_orrCircleSet_iff] at hz
      refine ⟨((d⁻¹ * y : K) : OnePoint K), ?_, ?_⟩
      · rw [coe_mem_orrCircleSet_iff]
        have hscale : (d * σ d) * ((b : K) * (d⁻¹ * y) * σ (d⁻¹ * y) -
            σ lam * (d⁻¹ * y) - lam * σ (d⁻¹ * y) - (a : K)) =
            (b' : K) * y * σ y - σ lam' * y - lam' * σ y - (a' : K) := by
          simp only [map_mul, map_inv₀, hlam, ha, hb]
          calc (d * σ d) * ((b : K) * (d⁻¹ * y) * ((σ d)⁻¹ * σ y) -
                σ lam * (d⁻¹ * y) - lam * ((σ d)⁻¹ * σ y) - (a : K))
            _ = (b : K) * (d * d⁻¹) * (σ d * (σ d)⁻¹) * y * σ y -
                (d * d⁻¹) * (σ d * σ lam * y) - (σ d * (σ d)⁻¹) * (d * lam * σ y) -
                d * σ d * (a : K) := by ring
            _ = (b : K) * y * σ y - σ d * σ lam * y - d * lam * σ y -
                d * σ d * (a : K) := by rw [mul_inv_cancel₀ hd0, mul_inv_cancel₀ hσd]; ring
        have hprod0 : (d * σ d) * ((b : K) * (d⁻¹ * y) * σ (d⁻¹ * y) -
            σ lam * (d⁻¹ * y) - lam * σ (d⁻¹ * y) - (a : K)) = 0 := hscale.trans hz
        exact (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hd0 hσd)
      · rw [CircleGeometry.affPGL_smul_coe]
        simp [mul_inv_cancel_left₀ hd0]

/-- Norm surjectivity in a finite quadratic extension $K / \mathrm{Fix}(\sigma)$: every
$d \in \mathrm{Fix}(\sigma)$ is of the form $u \sigma(u)$ for some $u \in K$. -/
theorem exists_mul_sigma_eq [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (d : CircleGeometry.miquelianSubfield σ) :
    ∃ u : K, u * σ u = d := by
  classical
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨0, by simp⟩
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have hqK : Nat.card K = q ^ 2 := hσ.natCard_eq_sq
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) hq2
  have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have hq1_le : 1 ≤ q := Nat.one_le_of_lt hq_pos
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype K := Fintype.ofFinite K
  have hmemF : ∀ u : Kˣ, u.1 * σ u.1 ∈ F := fun u ↦ by
    rw [CircleGeometry.mem_miquelianSubfield_iff, map_mul, hσ.2 u.1, mul_comm]
  let normHom : Kˣ →* Fˣ :=
    { toFun := fun u ↦ Units.mk0 ⟨u.1 * σ u.1, hmemF u⟩ (fun h ↦ by
        have h0 : u.1 * σ u.1 = 0 := congrArg Subtype.val h
        rcases mul_eq_zero.mp h0 with hu | hσu
        · exact u.ne_zero hu
        · exact u.ne_zero (σ.injective (hσu.trans (map_zero σ).symm)))
      map_one' := Units.ext (Subtype.ext (by simp))
      map_mul' := fun u v ↦ Units.ext (Subtype.ext <| by
        change (u.1 * v.1) * σ (u.1 * v.1) = (u.1 * σ u.1) * (v.1 * σ v.1)
        rw [map_mul]; ring) }
  have hker_card : Nat.card normHom.ker ≤ q + 1 := by
    let p : Polynomial K := Polynomial.X ^ (q + 1) - 1
    have hp0 : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (Nat.succ_pos q) 1
    have hsub : (normHom.ker : Set Kˣ) ⊆
        { u : Kˣ | u.1 ∈ p.roots } := by
      intro u hu
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hu
      have hu1 : u.1 * σ u.1 = 1 := congrArg (fun x : Fˣ ↦ (x.1 : K)) hu
      rw [hσ.sigma_eq_pow_natCard] at hu1
      change u.1 * u.1 ^ q = 1 at hu1
      have hpow : u.1 ^ (q + 1) = 1 := by rw [pow_succ', hu1]
      rw [Set.mem_ofPred_eq, Polynomial.mem_roots hp0, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        hpow, sub_self]
    have hinj : Function.Injective (fun u : normHom.ker ↦ (u.1.1 : K)) :=
      fun a b h ↦ Subtype.ext (Units.ext h)
    have hcard_le : Nat.card normHom.ker ≤ Multiset.card p.roots := by
      have hsub_fin : (Finset.univ.image (fun u : normHom.ker ↦ (u.1.1 : K))) ⊆
          p.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, -, rfl⟩
        exact Multiset.mem_toFinset.mpr (hsub u.2)
      calc Nat.card normHom.ker
        _ = Fintype.card normHom.ker := Nat.card_eq_fintype_card
        _ = (Finset.univ.image (fun u : normHom.ker ↦ (u.1.1 : K))).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub_fin
        _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le p.roots
    have hdeg_le : p.natDegree ≤ q + 1 := by
      have hp_eq : p = Polynomial.X ^ (q + 1) - Polynomial.C 1 := by simp [p]
      rw [hp_eq, Polynomial.natDegree_X_pow_sub_C]
    exact hcard_le.trans ((Polynomial.card_roots' p).trans hdeg_le)
  have hlagrange : Nat.card normHom.range * Nat.card normHom.ker = Nat.card Kˣ := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange normHom).toEquiv]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup normHom.ker).symm
  have hKunits : Nat.card Kˣ = (q + 1) * (q - 1) := by
    rw [Nat.card_units, hqK]
    zify [hq2_ge1, hq1_le]; ring
  have hFunits : Nat.card Fˣ = q - 1 := Nat.card_units F
  have hrange_ge : q - 1 ≤ Nat.card normHom.range := by
    rw [hKunits] at hlagrange
    have hpos_ker : 0 < Nat.card normHom.ker := Nat.card_pos
    nlinarith
  rw [← hFunits] at hrange_ge
  have hrange_le : Nat.card normHom.range ≤ Nat.card Fˣ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_le _
  have hrange_top : normHom.range = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (le_antisymm hrange_le hrange_ge)
  let dU : Fˣ := Units.mk0 d hd0
  have hd_mem : dU ∈ normHom.range := hrange_top ▸ Subgroup.mem_top dU
  obtain ⟨u, hu⟩ := hd_mem
  exact ⟨u.1, congrArg (fun x : Fˣ ↦ (x.1 : K)) hu⟩

/-- Every non-degenerate Orr parameter triple $(\lambda, a, b)$
($\lambda \sigma(\lambda) + a b \neq 0$) defines a circle in `CircleGeometry.MiquelianCircle σ`
(Section 2). -/
theorem orrCircleSet_isMiquelianCircle [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {lam : K} {a b : CircleGeometry.miquelianSubfield σ}
    (hd : lam * σ lam + (a : K) * (b : K) ≠ 0) :
    CircleGeometry.IsMiquelianCircle σ (orrCircleSet σ lam a b) := by
  classical
  have hσσ : ∀ x : K, σ (σ x) = x := hσ.2
  have haσ : σ (a : K) = (a : K) := a.2
  have hbσ : σ (b : K) = (b : K) := b.2
  obtain ⟨α, hα⟩ := hσ.exists_notMem_miquelianSubfield
  let δ : K := α - σ α
  have hδ0 : δ ≠ 0 := fun h ↦ hα (sub_eq_zero.mp h).symm
  have hσδ : σ δ = -δ := by dsimp only [δ]; rw [map_sub, hσσ α]; ring
  have hMC_det : lam * (-σ lam) - (a : K) * (b : K) ≠ 0 := by
    intro h0; apply hd; linear_combination -h0
  let MC : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk''
    (Matrix.of fun | 0, 0 => lam | 0, 1 => (a : K) | 1, 0 => (b : K) | 1, 1 => -σ lam)
    (by
      rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
      exact hMC_det)
  have hex_A : ∃ (A : GL (Fin 2) K) (c : Kˣ),
      (MC : Matrix (Fin 2) (Fin 2) K) * (A : Matrix (Fin 2) (Fin 2) K).map σ =
        c.1 • (A : Matrix (Fin 2) (Fin 2) K) := by
    by_cases hb0 : b = 0
    · have hbK : (b : K) = 0 := congrArg Subtype.val hb0
      have hlam0 : lam ≠ 0 := fun h ↦ hd (by simp [h, hbK])
      have hσlam0 : σ lam ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hlam0
      let A : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk''
        (Matrix.of fun
          | 0, 0 => lam * δ
          | 0, 1 => -((a : K) * α) / (σ lam * δ)
          | 1, 0 => 0
          | 1, 1 => 1)
        (by
          rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
          simp only [Matrix.of_apply, mul_one, mul_zero, sub_zero]
          exact mul_ne_zero hlam0 hδ0)
      let c : Kˣ := Units.mk0 (-σ lam) (neg_ne_zero.mpr hσlam0)
      refine ⟨A, c, Matrix.ext fun i j ↦ ?_⟩
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hMCval : ∀ r s, (MC : Matrix (Fin 2) (Fin 2) K) r s =
          (Matrix.of fun | 0, 0 => lam | 0, 1 => (a : K) | 1, 0 => (b : K) | 1, 1 => -σ lam) r s :=
        fun _ _ ↦ rfl
      have hAval : ∀ r s, (A : Matrix (Fin 2) (Fin 2) K) r s =
          (Matrix.of fun
            | 0, 0 => lam * δ
            | 0, 1 => -((a : K) * α) / (σ lam * δ)
            | 1, 0 => 0
            | 1, 1 => 1) r s := fun _ _ ↦ rfl
      rw [hMCval, hMCval, hAval, hAval, hAval]
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, c, Units.val_mk0, hbK]
      · rw [map_mul, map_zero, hσδ]; ring
      · rw [map_div₀, map_neg, map_mul, map_mul, haσ, hσσ lam, hσδ, map_one]
        field_simp [hlam0, hσlam0, hδ0]
        dsimp only [δ]; ring
      · simp
      · simp
    · have hbK : (b : K) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
      have hmemF : lam * σ lam + (a : K) * (b : K) ∈ CircleGeometry.miquelianSubfield σ := by
        rw [CircleGeometry.mem_miquelianSubfield_iff, map_add, map_mul, map_mul,
          hσσ lam, haσ, hbσ]
        ring
      obtain ⟨u, hu⟩ := exists_mul_sigma_eq hσ ⟨lam * σ lam + (a : K) * (b : K), hmemF⟩
      change u * σ u = lam * σ lam + (a : K) * (b : K) at hu
      have hu0 : u ≠ 0 := fun h ↦ hd (by rw [← hu, h, zero_mul])
      have hσu0 : σ u ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hu0
      let A : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk''
        (Matrix.of fun
          | 0, 0 => lam + u
          | 0, 1 => lam * σ α + u * α
          | 1, 0 => (b : K)
          | 1, 1 => (b : K) * σ α)
        (by
          rw [Matrix.det_fin_two, isUnit_iff_ne_zero]
          simp only [Matrix.of_apply]
          have hdet_eq : (lam + u) * ((b : K) * σ α) - (lam * σ α + u * α) * (b : K) =
              -(b : K) * u * δ := by
            dsimp only [δ]; ring
          rw [hdet_eq]
          exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hbK) hu0) hδ0)
      let c : Kˣ := Units.mk0 (σ u) hσu0
      refine ⟨A, c, Matrix.ext fun i j ↦ ?_⟩
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hMCval : ∀ r s, (MC : Matrix (Fin 2) (Fin 2) K) r s =
          (Matrix.of fun | 0, 0 => lam | 0, 1 => (a : K) | 1, 0 => (b : K) | 1, 1 => -σ lam) r s :=
        fun _ _ ↦ rfl
      have hAval : ∀ r s, (A : Matrix (Fin 2) (Fin 2) K) r s =
          (Matrix.of fun
            | 0, 0 => lam + u
            | 0, 1 => lam * σ α + u * α
            | 1, 0 => (b : K)
            | 1, 1 => (b : K) * σ α) r s := fun _ _ ↦ rfl
      rw [hMCval, hMCval, hAval, hAval, hAval]
      fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, c, Units.val_mk0]
      · rw [map_add, hbσ]
        calc lam * (σ lam + σ u) + (a : K) * (b : K)
          _ = (lam * σ lam + (a : K) * (b : K)) + lam * σ u := by ring
          _ = u * σ u + lam * σ u := by rw [hu]
          _ = σ u * (lam + u) := by ring
      · simp only [map_add, map_mul, hσσ, hbσ]
        calc lam * (σ lam * α + σ u * σ α) + (a : K) * ((b : K) * α)
          _ = (lam * σ lam + (a : K) * (b : K)) * α + lam * σ u * σ α := by ring
          _ = (u * σ u) * α + lam * σ u * σ α := by rw [hu]
          _ = σ u * (lam * σ α + u * α) := by ring
      · rw [map_add, hbσ]; ring
      · simp only [map_add, map_mul, hσσ, hbσ]; ring
  obtain ⟨A, c, hMCA⟩ := hex_A
  let g : PGL(2, K) := Matrix.ProjGenLinGroup.mk A
  refine ⟨g, ?_⟩
  have hMC_eq : Matrix.ProjGenLinGroup.mk MC * Matrix.ProjGenLinGroup.map σ.toRingHom g = g := by
    dsimp only [g]
    rw [Matrix.ProjGenLinGroup.map_mk, ← map_mul, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨c⁻¹, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    have hij : c⁻¹.1 * ((MC : Matrix (Fin 2) (Fin 2) K) *
        (A : Matrix (Fin 2) (Fin 2) K).map σ) i j =
        (A : Matrix (Fin 2) (Fin 2) K) i j := by
      have h0 := congrFun (congrFun hMCA i) j
      rw [h0, Matrix.smul_apply, smul_eq_mul, Units.inv_mul_cancel_left]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.GeneralLinearGroup.map_apply,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.map_apply] at hij ⊢
    fin_cases i <;> fin_cases j <;>
      simp at hij ⊢ <;>
      linear_combination hij
  have hinv_eq : CircleGeometry.circleInversion σ (CircleGeometry.mkMiquelianCircle σ g) =
      CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk MC) *
        CircleGeometry.onePointRingEquiv σ := by
    rw [CircleGeometry.circleInversion_mkCircle]
    ext z
    simp only [Equiv.Perm.mul_apply]
    have h1 := CircleGeometry.onePointRingEquiv_pglPerm σ g⁻¹ z
    rw [h1, ← Equiv.Perm.mul_apply, ← map_mul]
    congr 2
    have h2 : Matrix.ProjGenLinGroup.mk MC =
        g * (Matrix.ProjGenLinGroup.map σ.toRingHom g)⁻¹ :=
      eq_mul_inv_of_mul_eq hMC_eq
    rw [h2, map_inv]
  ext z
  have hfix : z ∈ CircleGeometry.pglToPermHom K g '' CircleGeometry.miquelianBaseCircle σ ↔
      CircleGeometry.circleInversion σ (CircleGeometry.mkMiquelianCircle σ g) z = z :=
    (CircleGeometry.circleInversion_fix_iff σ (CircleGeometry.mkMiquelianCircle σ g) z).symm
  rw [hfix, hinv_eq]
  cases z with
  | infty =>
    rw [infty_mem_orrCircleSet_iff]
    change b = 0 ↔ CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk MC) ∞ = ∞
    rw [CircleGeometry.pglToPermHom_mk_infty]
    have hMC10 : MC 1 0 = (b : K) := rfl
    have hMC00 : MC 0 0 = lam := rfl
    rw [hMC10, hMC00]
    split_ifs with hb0
    · exact ⟨fun _ ↦ rfl, fun _ ↦ Subtype.ext hb0⟩
    · refine ⟨fun h ↦ absurd (congrArg Subtype.val h) hb0,
        fun h ↦ absurd h (OnePoint.coe_ne_infty _)⟩
  | coe x =>
    rw [coe_mem_orrCircleSet_iff]
    change (b : K) * x * σ x - σ lam * x - lam * σ x - (a : K) = 0 ↔
      CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk MC) (σ x) = (x : OnePoint K)
    rw [CircleGeometry.pglToPermHom_mk_coe]
    have hMC10 : MC 1 0 = (b : K) := rfl
    have hMC11 : MC 1 1 = -σ lam := rfl
    have hMC00 : MC 0 0 = lam := rfl
    have hMC01 : MC 0 1 = (a : K) := rfl
    rw [hMC10, hMC11, hMC00, hMC01]
    have hden_eq : (b : K) * σ x + -σ lam = (b : K) * σ x - σ lam := (sub_eq_add_neg _ _).symm
    rw [hden_eq]
    split_ifs with hden
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (OnePoint.infty_ne_coe x)⟩
      have hnum : lam * σ x + (a : K) = 0 := by linear_combination x * hden - h
      exfalso; apply hd
      linear_combination (b : K) * hnum - lam * hden
    · rw [OnePoint.coe_eq_coe, div_eq_iff hden]
      refine ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Packaged `CircleGeometry.MiquelianCircle` associated to Orr parameters $(\lambda, a, b)$
with $\lambda \sigma(\lambda) + a b \neq 0$ (Section 2). -/
noncomputable def orrCircle [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {lam : K} {a b : CircleGeometry.miquelianSubfield σ}
    (hd : lam * σ lam + (a : K) * (b : K) ≠ 0) :
    CircleGeometry.MiquelianCircle σ :=
  ⟨orrCircleSet σ lam a b, orrCircleSet_isMiquelianCircle hσ hd⟩

@[simp, grind =] lemma coe_orrCircle [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {lam : K} {a b : CircleGeometry.miquelianSubfield σ}
    (hd : lam * σ lam + (a : K) * (b : K) ≠ 0) :
    (orrCircle hσ hd).1 = orrCircleSet σ lam a b := rfl

end OrrParametrization

/-! ### Associated Matrix $M_C$ and Intersection Discriminant $\Delta(C, D)$ -/

section OrrDiscriminant

variable {K : Type*} [Field K]

/-- Orr's $2 \times 2$ matrix $M_C = \bigl(\begin{smallmatrix} \lambda & a \\
b & -\sigma(\lambda) \end{smallmatrix}\bigr)$ attached to $C(\lambda, a, b)$ (Section 2). -/
def orrMatrix (σ : K ≃+* K) (lam : K) (a b : CircleGeometry.miquelianSubfield σ) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun | 0, 0 => lam | 0, 1 => (a : K) | 1, 0 => (b : K) | 1, 1 => -σ lam

lemma orrMatrix_def (σ : K ≃+* K) (lam : K) (a b : CircleGeometry.miquelianSubfield σ) :
    orrMatrix σ lam a b =
      Matrix.of fun | 0, 0 => lam | 0, 1 => (a : K) | 1, 0 => (b : K) | 1, 1 => -σ lam := rfl

@[simp] lemma det_orrMatrix (σ : K ≃+* K) (lam : K) (a b : CircleGeometry.miquelianSubfield σ) :
    (orrMatrix σ lam a b).det = -(lam * σ lam + (a : K) * (b : K)) := by
  rw [Matrix.det_fin_two]
  simp only [orrMatrix, Matrix.of_apply]
  ring

/-- Orr's intersection discriminant
$\Delta(C, D) = \frac{1}{4}\left(|M_C + M_D| - |M_C| - |M_D|\right)^2 - |M_C||M_D|$
in $F = \mathrm{Fix}(\sigma)$ (Section 2). -/
noncomputable def orrDiscriminant (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (lam₁ : K) (a₁ b₁ : CircleGeometry.miquelianSubfield σ)
    (lam₂ : K) (a₂ b₂ : CircleGeometry.miquelianSubfield σ) :
    CircleGeometry.miquelianSubfield σ :=
  let M₁ := orrMatrix σ lam₁ a₁ b₁
  let M₂ := orrMatrix σ lam₂ a₂ b₂
  let d : K := ((M₁ + M₂).det - M₁.det - M₂.det) ^ 2 / 4 - M₁.det * M₂.det
  ⟨d, by
    have ha₁σ : σ (a₁ : K) = (a₁ : K) := a₁.2
    have hb₁σ : σ (b₁ : K) = (b₁ : K) := b₁.2
    have ha₂σ : σ (a₂ : K) = (a₂ : K) := a₂.2
    have hb₂σ : σ (b₂ : K) = (b₂ : K) := b₂.2
    have hdet1 : M₁.det = -(lam₁ * σ lam₁ + (a₁ : K) * (b₁ : K)) := det_orrMatrix σ lam₁ a₁ b₁
    have hdet2 : M₂.det = -(lam₂ * σ lam₂ + (a₂ : K) * (b₂ : K)) := det_orrMatrix σ lam₂ a₂ b₂
    have hdet12 : (M₁ + M₂).det =
        -((lam₁ + lam₂) * σ (lam₁ + lam₂) + ((a₁ : K) + (a₂ : K)) * ((b₁ : K) + (b₂ : K))) := by
      rw [Matrix.det_fin_two]
      simp only [M₁, M₂, orrMatrix, Matrix.add_apply, Matrix.of_apply, map_add]
      ring
    have hd_eq : d =
        (lam₁ * σ lam₂ + σ lam₁ * lam₂ + (a₁ : K) * (b₂ : K) + (a₂ : K) * (b₁ : K)) ^ 2 / 4 -
          (lam₁ * σ lam₁ + (a₁ : K) * (b₁ : K)) * (lam₂ * σ lam₂ + (a₂ : K) * (b₂ : K)) := by
      dsimp only [d]
      rw [hdet12, hdet1, hdet2, map_add]
      ring
    rw [CircleGeometry.mem_miquelianSubfield_iff, hd_eq]
    simp only [map_sub, map_div₀, map_pow, map_add, map_mul, map_ofNat, ha₁σ, hb₁σ, ha₂σ, hb₂σ,
      hσ _]
    ring⟩

lemma orrDiscriminant_def (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (lam₁ : K) (a₁ b₁ : CircleGeometry.miquelianSubfield σ)
    (lam₂ : K) (a₂ b₂ : CircleGeometry.miquelianSubfield σ) :
    (orrDiscriminant σ hσ lam₁ a₁ b₁ lam₂ a₂ b₂ : K) =
      (((orrMatrix σ lam₁ a₁ b₁ + orrMatrix σ lam₂ a₂ b₂).det -
        (orrMatrix σ lam₁ a₁ b₁).det - (orrMatrix σ lam₂ a₂ b₂).det) ^ 2 / 4 -
        (orrMatrix σ lam₁ a₁ b₁).det * (orrMatrix σ lam₂ a₂ b₂).det) := rfl

/-- Expanded bilinear-form formula for Orr's intersection discriminant $\Delta(C, D)$
(Section 2 and Proposition 6.1). -/
theorem orrDiscriminant_val (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (lam₁ : K) (a₁ b₁ : CircleGeometry.miquelianSubfield σ)
    (lam₂ : K) (a₂ b₂ : CircleGeometry.miquelianSubfield σ) :
    (orrDiscriminant σ hσ lam₁ a₁ b₁ lam₂ a₂ b₂ : K) =
      (lam₁ * σ lam₂ + σ lam₁ * lam₂ + (a₁ : K) * (b₂ : K) + (a₂ : K) * (b₁ : K)) ^ 2 / 4 -
        (lam₁ * σ lam₁ + (a₁ : K) * (b₁ : K)) * (lam₂ * σ lam₂ + (a₂ : K) * (b₂ : K)) := by
  dsimp only [orrDiscriminant]
  rw [det_orrMatrix, det_orrMatrix, Matrix.det_fin_two]
  simp only [orrMatrix, Matrix.add_apply, Matrix.of_apply]
  ring

theorem orrDiscriminant_comm (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (lam₁ : K) (a₁ b₁ : CircleGeometry.miquelianSubfield σ)
    (lam₂ : K) (a₂ b₂ : CircleGeometry.miquelianSubfield σ) :
    orrDiscriminant σ hσ lam₁ a₁ b₁ lam₂ a₂ b₂ =
      orrDiscriminant σ hσ lam₂ a₂ b₂ lam₁ a₁ b₁ := by
  ext
  rw [orrDiscriminant_val, orrDiscriminant_val]
  ring

private noncomputable def orrActParam {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (G : GL (Fin 2) K) (lam : K) (a b : CircleGeometry.miquelianSubfield σ) :
    K × CircleGeometry.miquelianSubfield σ × CircleGeometry.miquelianSubfield σ :=
  let g00 := G 0 0; let g01 := G 0 1; let g10 := G 1 0; let g11 := G 1 1
  let lam' : K := g00 * lam * σ g11 - g00 * (a : K) * σ g10 +
    g01 * (b : K) * σ g11 + g01 * σ lam * σ g10
  let a'K : K := g00 * (a : K) * σ g00 - g00 * lam * σ g01 -
    g01 * σ lam * σ g00 - g01 * (b : K) * σ g01
  let b'K : K := g11 * (b : K) * σ g11 + g10 * lam * σ g11 +
    g11 * σ lam * σ g10 - g10 * (a : K) * σ g10
  ⟨lam',
   ⟨a'K, by
     have haσ : σ (a : K) = (a : K) := a.2
     have hbσ : σ (b : K) = (b : K) := b.2
     rw [CircleGeometry.mem_miquelianSubfield_iff]
     dsimp only [a'K]
     simp only [map_sub, map_mul, haσ, hbσ, hσ _]
     ring⟩,
   ⟨b'K, by
     have haσ : σ (a : K) = (a : K) := a.2
     have hbσ : σ (b : K) = (b : K) := b.2
     rw [CircleGeometry.mem_miquelianSubfield_iff]
     dsimp only [b'K]
     simp only [map_sub, map_add, map_mul, haσ, hbσ, hσ _]
     ring⟩⟩

private lemma orrActParam_quad {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (G : GL (Fin 2) K) (lam : K) (a b : CircleGeometry.miquelianSubfield σ) (U V : K) :
    let p := orrActParam hσ G lam a b
    let Ndet := (G 0 0 * G 1 1 - G 0 1 * G 1 0) *
      (σ (G 0 0) * σ (G 1 1) - σ (G 0 1) * σ (G 1 0))
    (p.2.2 : K) * (G 0 0 * U + G 0 1 * V) * σ (G 0 0 * U + G 0 1 * V) -
      σ p.1 * (G 0 0 * U + G 0 1 * V) * σ (G 1 0 * U + G 1 1 * V) -
      p.1 * σ (G 0 0 * U + G 0 1 * V) * (G 1 0 * U + G 1 1 * V) -
      (p.2.1 : K) * (G 1 0 * U + G 1 1 * V) * σ (G 1 0 * U + G 1 1 * V) =
    Ndet * ((b : K) * U * σ U - σ lam * U * σ V - lam * σ U * V - (a : K) * V * σ V) := by
  intro p Ndet
  have haσ : σ (a : K) = (a : K) := a.2
  have hbσ : σ (b : K) = (b : K) := b.2
  dsimp only [p, Ndet, orrActParam]
  simp only [map_add, map_sub, map_mul, haσ, hbσ, hσ _]
  ring

private lemma pgl_image_orrCircleSet {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (G : GL (Fin 2) K) (lam : K) (a b : CircleGeometry.miquelianSubfield σ) :
    let p := orrActParam hσ G lam a b
    CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G) '' orrCircleSet σ lam a b =
      orrCircleSet σ p.1 p.2.1 p.2.2 := by
  classical
  intro p
  have hσ1 : σ 1 = 1 := map_one σ
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using G.det_ne_zero
  have hσdet : σ (G 0 0) * σ (G 1 1) - σ (G 0 1) * σ (G 1 0) ≠ 0 := by
    intro h0; apply hdet; apply σ.injective; simp [map_sub, map_mul, h0]
  have hNdet : (G 0 0 * G 1 1 - G 0 1 * G 1 0) *
      (σ (G 0 0) * σ (G 1 1) - σ (G 0 1) * σ (G 1 0)) ≠ 0 :=
    mul_ne_zero hdet hσdet
  have hsub : CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G) ''
      orrCircleSet σ lam a b ⊆ orrCircleSet σ p.1 p.2.1 p.2.2 := by
    rintro _ ⟨w, hw, rfl⟩
    cases w with
    | infty =>
      rw [infty_mem_orrCircleSet_iff] at hw
      have hb0 : (b : K) = 0 := congrArg Subtype.val hw
      rw [CircleGeometry.pglToPermHom_mk_infty]
      by_cases h10 : G 1 0 = 0
      · simp only [h10, ↓reduceIte, infty_mem_orrCircleSet_iff]
        exact Subtype.ext (by dsimp only [p, orrActParam]; simp [h10, hb0])
      · simp only [h10, ↓reduceIte, coe_mem_orrCircleSet_iff]
        have h := orrActParam_quad hσ G lam a b 1 0
        simp only [mul_one, mul_zero, add_zero, sub_zero, hb0, zero_mul, map_zero] at h
        have hσ10 : σ (G 1 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr h10
        have hclear : (G 1 0 * σ (G 1 0)) *
            ((p.2.2 : K) * (G 0 0 / G 1 0) * σ (G 0 0 / G 1 0) -
              σ p.1 * (G 0 0 / G 1 0) - p.1 * σ (G 0 0 / G 1 0) - (p.2.1 : K)) = 0 := by
          simp only [map_div₀]
          field_simp [h10, hσ10]
          linear_combination h
        exact (mul_eq_zero.mp hclear).resolve_left (mul_ne_zero h10 hσ10)
    | coe u =>
      rw [coe_mem_orrCircleSet_iff] at hw
      rw [CircleGeometry.pglToPermHom_mk_coe]
      by_cases hden : G 1 0 * u + G 1 1 = 0
      · simp only [hden, ↓reduceIte, infty_mem_orrCircleSet_iff]
        ext
        have h := orrActParam_quad hσ G lam a b u 1
        simp only [hσ1] at h
        simp only [mul_one, mul_zero, hden, map_zero, sub_zero] at h
        rw [hw, mul_zero] at h
        have hnum : G 0 0 * u + G 0 1 ≠ 0 := by
          intro h0; apply hdet
          have h11 : G 1 1 = -(G 1 0 * u) := eq_neg_of_add_eq_zero_right hden
          have h01 : G 0 1 = -(G 0 0 * u) := eq_neg_of_add_eq_zero_right h0
          rw [h11, h01]; ring
        have hσnum : σ (G 0 0 * u + G 0 1) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hnum
        have h12 : (p.2.2 : K) * (G 0 0 * u + G 0 1) = 0 :=
          (mul_eq_zero.mp h).resolve_right hσnum
        exact (mul_eq_zero.mp h12).resolve_right hnum
      · simp only [hden, ↓reduceIte, coe_mem_orrCircleSet_iff]
        have h := orrActParam_quad hσ G lam a b u 1
        simp only [hσ1] at h
        simp only [mul_one] at h
        rw [hw, mul_zero] at h
        have hσden : σ (G 1 0 * u + G 1 1) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hden
        have hclear : ((G 1 0 * u + G 1 1) * σ (G 1 0 * u + G 1 1)) *
            ((p.2.2 : K) * ((G 0 0 * u + G 0 1) / (G 1 0 * u + G 1 1)) *
                σ ((G 0 0 * u + G 0 1) / (G 1 0 * u + G 1 1)) -
              σ p.1 * ((G 0 0 * u + G 0 1) / (G 1 0 * u + G 1 1)) -
              p.1 * σ ((G 0 0 * u + G 0 1) / (G 1 0 * u + G 1 1)) - (p.2.1 : K)) = 0 := by
          simp only [map_div₀]
          field_simp [hden, hσden]
          simp only [mul_comm u (G 0 0)]
          linear_combination h
        exact (mul_eq_zero.mp hclear).resolve_left (mul_ne_zero hden hσden)
  refine Set.Subset.antisymm hsub fun z hz ↦ ?_
  generalize hw_def : CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G)⁻¹ z = w
  have hzw : CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G) w = z := by
    rw [← hw_def]
    exact (CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G)).apply_symm_apply z
  refine ⟨w, ?_, hzw⟩
  rw [← hzw] at hz
  cases w with
  | infty =>
    rw [infty_mem_orrCircleSet_iff]
    rw [CircleGeometry.pglToPermHom_mk_infty] at hz
    have hQ10 : (p.2.2 : K) * (G 0 0) * σ (G 0 0) -
        σ p.1 * (G 0 0) * σ (G 1 0) -
        p.1 * σ (G 0 0) * (G 1 0) -
        (p.2.1 : K) * (G 1 0) * σ (G 1 0) = 0 := by
      by_cases h10 : G 1 0 = 0
      · simp only [h10, ↓reduceIte, infty_mem_orrCircleSet_iff] at hz
        have hb'0 : (p.2.2 : K) = 0 := congrArg Subtype.val hz
        simp [h10, hb'0]
      · simp only [h10, ↓reduceIte, coe_mem_orrCircleSet_iff] at hz
        have hσ10 : σ (G 1 0) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr h10
        have hclear : (G 1 0 * σ (G 1 0)) *
            ((p.2.2 : K) * (G 0 0 / G 1 0) * σ (G 0 0 / G 1 0) -
              σ p.1 * (G 0 0 / G 1 0) - p.1 * σ (G 0 0 / G 1 0) - (p.2.1 : K)) = 0 := by
          rw [hz, mul_zero]
        simp only [map_div₀] at hclear
        field_simp [h10, hσ10] at hclear
        linear_combination hclear
    have h := orrActParam_quad hσ G lam a b 1 0
    simp only [hσ1] at h
    simp only [mul_one, mul_zero, add_zero, sub_zero, map_zero] at h
    have hprod : ((G 0 0 * G 1 1 - G 0 1 * G 1 0) *
        (σ (G 0 0) * σ (G 1 1) - σ (G 0 1) * σ (G 1 0))) * (b : K) = 0 :=
      h.symm.trans hQ10
    exact Subtype.ext ((mul_eq_zero.mp hprod).resolve_left hNdet)
  | coe u =>
    rw [coe_mem_orrCircleSet_iff]
    rw [CircleGeometry.pglToPermHom_mk_coe] at hz
    have hQu1 : (p.2.2 : K) * (G 0 0 * u + G 0 1) * σ (G 0 0 * u + G 0 1) -
        σ p.1 * (G 0 0 * u + G 0 1) * σ (G 1 0 * u + G 1 1) -
        p.1 * σ (G 0 0 * u + G 0 1) * (G 1 0 * u + G 1 1) -
        (p.2.1 : K) * (G 1 0 * u + G 1 1) * σ (G 1 0 * u + G 1 1) = 0 := by
      by_cases hden : G 1 0 * u + G 1 1 = 0
      · simp only [hden, ↓reduceIte, infty_mem_orrCircleSet_iff] at hz
        have hb'0 : (p.2.2 : K) = 0 := congrArg Subtype.val hz
        simp [hden, hb'0]
      · simp only [hden, ↓reduceIte, coe_mem_orrCircleSet_iff] at hz
        have hσden : σ (G 1 0 * u + G 1 1) ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hden
        have hclear : ((G 1 0 * u + G 1 1) * σ (G 1 0 * u + G 1 1)) *
            ((p.2.2 : K) * ((G 0 0 * u + G 0 1) / (G 1 0 * u + G 1 1)) *
                σ ((G 0 0 * u + G 0 1) / (G 1 0 * u + G 1 1)) -
              σ p.1 * ((G 0 0 * u + G 0 1) / (G 1 0 * u + G 1 1)) -
              p.1 * σ ((G 0 0 * u + G 0 1) / (G 1 0 * u + G 1 1)) - (p.2.1 : K)) = 0 := by
          rw [hz, mul_zero]
        simp only [map_div₀] at hclear
        field_simp [hden, hσden] at hclear
        simp only [mul_comm u (G 0 0)] at hclear
        linear_combination hclear
    have h := orrActParam_quad hσ G lam a b u 1
    simp only [hσ1] at h
    simp only [mul_one] at h
    have hprod : ((G 0 0 * G 1 1 - G 0 1 * G 1 0) *
        (σ (G 0 0) * σ (G 1 1) - σ (G 0 1) * σ (G 1 0))) *
        ((b : K) * u * σ u - σ lam * u - lam * σ u - (a : K)) = 0 :=
      h.symm.trans hQu1
    exact (mul_eq_zero.mp hprod).resolve_left hNdet

private lemma orrDiscriminant_actParam {σ : K ≃+* K} (hσ : Function.Involutive σ)
    (hfourK : (4 : K) ≠ 0) (G : GL (Fin 2) K)
    (l1 : K) (a1 b1 : CircleGeometry.miquelianSubfield σ)
    (l2 : K) (a2 b2 : CircleGeometry.miquelianSubfield σ) :
    ∃ NdetF : CircleGeometry.miquelianSubfield σ, NdetF ≠ 0 ∧
      let p1 := orrActParam hσ G l1 a1 b1
      let p2 := orrActParam hσ G l2 a2 b2
      orrDiscriminant σ hσ p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 =
        NdetF ^ 2 * orrDiscriminant σ hσ l1 a1 b1 l2 a2 b2 := by
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using G.det_ne_zero
  have hσdet : σ (G 0 0) * σ (G 1 1) - σ (G 0 1) * σ (G 1 0) ≠ 0 := by
    intro h0; apply hdet; apply σ.injective; simp [map_sub, map_mul, h0]
  let Ndet : K := (G 0 0 * G 1 1 - G 0 1 * G 1 0) *
    (σ (G 0 0) * σ (G 1 1) - σ (G 0 1) * σ (G 1 0))
  have hNdet : Ndet ≠ 0 := mul_ne_zero hdet hσdet
  let NdetF : CircleGeometry.miquelianSubfield σ := ⟨Ndet, by
    rw [CircleGeometry.mem_miquelianSubfield_iff]
    dsimp only [Ndet]
    simp only [map_sub, map_mul, hσ _]
    ring⟩
  refine ⟨NdetF, fun h ↦ hNdet (congrArg Subtype.val h), Subtype.ext ?_⟩
  let A : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => G 0 0
    | 0, 1 => G 0 1
    | 1, 0 => G 1 0
    | 1, 1 => G 1 1
  let B : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => σ (G 1 1)
    | 0, 1 => -σ (G 0 1)
    | 1, 0 => -σ (G 1 0)
    | 1, 1 => σ (G 0 0)
  have hAB : A.det * B.det = Ndet := by
    simp only [A, B, Matrix.det_fin_two, Matrix.of_apply, Ndet]
    ring
  have hM : ∀ (l : K) (a b : CircleGeometry.miquelianSubfield σ),
      let p := orrActParam hσ G l a b
      orrMatrix σ p.1 p.2.1 p.2.2 = A * orrMatrix σ l a b * B := by
    intro l a b p
    have ha : σ (a : K) = (a : K) := a.2
    have hb : σ (b : K) = (b : K) := b.2
    have hσl : σ (σ l) = l := hσ l
    have hσ10 : σ (σ (G 1 0)) = G 1 0 := hσ (G 1 0)
    have hσ11 : σ (σ (G 1 1)) = G 1 1 := hσ (G 1 1)
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [p, A, B, orrActParam, orrMatrix, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.of_apply, map_sub, map_add, map_mul, ha, hb, hσl, hσ10, hσ11]
        ring
  have hdet1 : (orrMatrix σ (orrActParam hσ G l1 a1 b1).1
      (orrActParam hσ G l1 a1 b1).2.1 (orrActParam hσ G l1 a1 b1).2.2).det =
      Ndet * (orrMatrix σ l1 a1 b1).det := by
    rw [hM l1 a1 b1, Matrix.det_mul, Matrix.det_mul, ← hAB]
    ring
  have hdet2 : (orrMatrix σ (orrActParam hσ G l2 a2 b2).1
      (orrActParam hσ G l2 a2 b2).2.1 (orrActParam hσ G l2 a2 b2).2.2).det =
      Ndet * (orrMatrix σ l2 a2 b2).det := by
    rw [hM l2 a2 b2, Matrix.det_mul, Matrix.det_mul, ← hAB]
    ring
  have hdet12 : (orrMatrix σ (orrActParam hσ G l1 a1 b1).1
      (orrActParam hσ G l1 a1 b1).2.1 (orrActParam hσ G l1 a1 b1).2.2 +
      orrMatrix σ (orrActParam hσ G l2 a2 b2).1
      (orrActParam hσ G l2 a2 b2).2.1 (orrActParam hσ G l2 a2 b2).2.2).det =
      Ndet * (orrMatrix σ l1 a1 b1 + orrMatrix σ l2 a2 b2).det := by
    rw [hM l1 a1 b1, hM l2 a2 b2, ← Matrix.add_mul, ← Matrix.mul_add,
      Matrix.det_mul, Matrix.det_mul, ← hAB]
    ring
  rw [Subring.coe_mul, SubmonoidClass.coe_pow]
  change (orrDiscriminant σ hσ _ _ _ _ _ _ : K) =
    (NdetF : K) ^ 2 * (orrDiscriminant σ hσ _ _ _ _ _ _ : K)
  dsimp only [orrDiscriminant, NdetF]
  rw [hdet12, hdet1, hdet2]
  field_simp [hfourK]

/-- **Orr's intersection trichotomy (Section 2)**: over $M(q)$ with $q$ odd (`ringChar F ≠ 2`),
two distinct circles $C = C(\lambda_1, a_1, b_1)$ and $D = C(\lambda_2, a_2, b_2)$ are disjoint
($|C \cap D| = 0$), tangent ($|C \cap D| = 1$), or secant ($|C \cap D| = 2$) according as
$\Delta(C, D)$ is a nonzero square, $0$, or a nonsquare in $F = \mathrm{Fix}(\sigma)$. -/
theorem orrDiscriminant_trichotomy [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    (hodd : ringChar (CircleGeometry.miquelianSubfield σ) ≠ 2)
    {lam₁ : K} {a₁ b₁ : CircleGeometry.miquelianSubfield σ}
    {lam₂ : K} {a₂ b₂ : CircleGeometry.miquelianSubfield σ}
    (hd₁ : lam₁ * σ lam₁ + (a₁ : K) * (b₁ : K) ≠ 0)
    (hd₂ : lam₂ * σ lam₂ + (a₂ : K) * (b₂ : K) ≠ 0)
    (hne : orrCircleSet σ lam₁ a₁ b₁ ≠ orrCircleSet σ lam₂ a₂ b₂) :
    ((orrCircleSet σ lam₁ a₁ b₁ ∩ orrCircleSet σ lam₂ a₂ b₂).ncard = 0 ↔
        ∃ s : CircleGeometry.miquelianSubfield σ,
          s ≠ 0 ∧ orrDiscriminant σ hσ.2 lam₁ a₁ b₁ lam₂ a₂ b₂ = s ^ 2) ∧
    ((orrCircleSet σ lam₁ a₁ b₁ ∩ orrCircleSet σ lam₂ a₂ b₂).ncard = 1 ↔
        orrDiscriminant σ hσ.2 lam₁ a₁ b₁ lam₂ a₂ b₂ = 0) ∧
    ((orrCircleSet σ lam₁ a₁ b₁ ∩ orrCircleSet σ lam₂ a₂ b₂).ncard = 2 ↔
        ¬ IsSquare (orrDiscriminant σ hσ.2 lam₁ a₁ b₁ lam₂ a₂ b₂)) := by
  classical
  have hσσ : ∀ x : K, σ (σ x) = x := hσ.2
  let F := CircleGeometry.miquelianSubfield σ
  have _ : Finite F := Subtype.finite
  have _ : Fintype F := Fintype.ofFinite F
  have _ : Fintype K := Fintype.ofFinite K
  have _ : Algebra.IsQuadraticExtension F K := ⟨hσ.finrank_eq_two⟩
  have htwoF : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have htwoK : (2 : K) ≠ 0 := fun h ↦ htwoF (Subtype.ext h)
  have hfourK : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero htwoK htwoK
  -- Reduce to the case where circle 1 is the base circle $C(\delta, 0, 0) = \mathbb{P}^1(F)$
  -- via $\mathrm{PGL}(2, K)$ transitivity on circles.
  obtain ⟨α, hα⟩ := hσ.exists_notMem_miquelianSubfield
  let δ : K := α - σ α
  have hδ0 : δ ≠ 0 := fun h ↦ hα (sub_eq_zero.mp h).symm
  have hσδ : σ δ = -δ := by dsimp only [δ]; rw [map_sub, hσσ α]; ring
  have hδ2_mem : δ ^ 2 ∈ F := by
    rw [CircleGeometry.mem_miquelianSubfield_iff, map_pow, hσδ]
    ring
  let η : F := ⟨δ ^ 2, hδ2_mem⟩
  have hη_nonsq : ¬ IsSquare η := by
    rintro ⟨s, hs⟩
    have hs2 : δ ^ 2 = s.1 ^ 2 := by rw [← sq] at hs; exact congrArg Subtype.val hs
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with hpos | hneg
    · have hneg_δ : -δ = δ :=
        calc -δ = σ δ := hσδ.symm
        _ = σ s.1 := congrArg σ hpos
        _ = s.1 := s.2
        _ = δ := hpos.symm
      exact hδ0 (mul_left_cancel₀ htwoK (by linear_combination -hneg_δ))
    · have hneg_δ : -δ = δ :=
        calc -δ = σ δ := hσδ.symm
        _ = σ (-s.1) := congrArg σ hneg
        _ = -σ s.1 := map_neg σ s.1
        _ = -s.1 := congrArg Neg.neg s.2
        _ = δ := hneg.symm
      exact hδ0 (mul_left_cancel₀ htwoK (by linear_combination -hneg_δ))
  -- Product of two nonsquares in $F^\times$ is a nonzero square (Euler's criterion).
  have hnonsq_mul : ∀ x y : F, ¬ IsSquare x → ¬ IsSquare y →
      ∃ s : F, s ≠ 0 ∧ x * y = s ^ 2 := by
    intro x y hx hy
    have hx0 : x ≠ 0 := fun h ↦ hx ⟨0, by simp [h]⟩
    have hy0 : y ≠ 0 := fun h ↦ hy ⟨0, by simp [h]⟩
    let m := Fintype.card F / 2
    have hF_odd : Odd (Fintype.card F) :=
      Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hodd)
    have hm2 : 2 * m = Fintype.card F - 1 := by
      rcases hF_odd with ⟨k, hk⟩
      have : m = k := by dsimp only [m]; omega
      omega
    have hpow_neg1 : ∀ z : F, z ≠ 0 → ¬ IsSquare z → z ^ m = -1 := by
      intro z hz0 hnz
      have h2 : (z ^ m) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, hm2]
        exact FiniteField.pow_card_sub_one_eq_one z hz0
      rcases sq_eq_one_iff.mp h2 with h1 | hm1
      · exact False.elim (hnz ((FiniteField.isSquare_iff hodd hz0).mpr h1))
      · exact hm1
    have hxy_pow : (x * y) ^ m = 1 := by
      rw [mul_pow, hpow_neg1 x hx0 hx, hpow_neg1 y hy0 hy, neg_one_mul, neg_neg]
    obtain ⟨s, hs⟩ := (FiniteField.isSquare_iff hodd (mul_ne_zero hx0 hy0)).mpr hxy_pow
    refine ⟨s, fun hs0 ↦ mul_ne_zero hx0 hy0 (by rw [hs, hs0, zero_mul]), ?_⟩
    rw [sq]; exact hs
  -- Base circle $C(\delta, 0, 0)$ equals `CircleGeometry.miquelianBaseCircle σ`.
  have hbase_eq : orrCircleSet σ δ 0 0 = CircleGeometry.miquelianBaseCircle σ := by
    ext z
    cases z with
    | infty => simp
    | coe x =>
      rw [coe_mem_orrCircleSet_iff, CircleGeometry.coe_mem_miquelianBaseCircle_iff,
        CircleGeometry.mem_miquelianSubfield_iff]
      simp only [ZeroMemClass.coe_zero, zero_mul, hσδ, neg_mul, sub_zero]
      constructor
      · intro h
        have hmul : δ * (x - σ x) = 0 := by linear_combination h
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hδ0)).symm
      · intro h; rw [h]; ring
  -- Transport circle 1 to `miquelianBaseCircle σ = orrCircleSet σ δ 0 0`.
  obtain ⟨g, hg⟩ := orrCircleSet_isMiquelianCircle hσ hd₁
  induction hginv : g⁻¹ using Matrix.ProjGenLinGroup.induction_on with | mk G =>
  have hg_img : CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G) ''
      orrCircleSet σ lam₁ a₁ b₁ = orrCircleSet σ δ 0 0 := by
    rw [← hginv, hg]
    ext z
    simp only [Set.mem_image, exists_exists_and_eq_and, ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Equiv.Perm.coe_one, id_eq, exists_eq_right, hbase_eq]
  let p1 := orrActParam hσ.2 G lam₁ a₁ b₁
  let p2 := orrActParam hσ.2 G lam₂ a₂ b₂
  have hp1_eq : orrCircleSet σ p1.1 p1.2.1 p1.2.2 = orrCircleSet σ δ 0 0 :=
    (pgl_image_orrCircleSet hσ.2 G lam₁ a₁ b₁).symm.trans hg_img
  have hp2_img : CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G) ''
      orrCircleSet σ lam₂ a₂ b₂ = orrCircleSet σ p2.1 p2.2.1 p2.2.2 :=
    pgl_image_orrCircleSet hσ.2 G lam₂ a₂ b₂
  have hp1_inf : ∞ ∈ orrCircleSet σ p1.1 p1.2.1 p1.2.2 := hp1_eq ▸ (by simp [hbase_eq])
  have hp1_zero : ((0 : K) : OnePoint K) ∈ orrCircleSet σ p1.1 p1.2.1 p1.2.2 :=
    hp1_eq ▸ (by simp [hbase_eq])
  have hp1_one : ((1 : K) : OnePoint K) ∈ orrCircleSet σ p1.1 p1.2.1 p1.2.2 :=
    hp1_eq ▸ (by simp [hbase_eq])
  have hb1' : p1.2.2 = 0 := hp1_inf
  have ha1' : p1.2.1 = 0 := by
    rw [coe_mem_orrCircleSet_iff] at hp1_zero
    simp only [map_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero] at hp1_zero
    exact Subtype.ext hp1_zero
  have hσlam1' : σ p1.1 = -p1.1 := by
    rw [coe_mem_orrCircleSet_iff, hb1', ha1'] at hp1_one
    simp only [ZeroMemClass.coe_zero, map_one, mul_one, sub_zero, zero_sub] at hp1_one
    linear_combination -hp1_one
  have hlam1'_ne : p1.1 ≠ 0 := by
    intro h0
    have : ((α : K) : OnePoint K) ∈ orrCircleSet σ p1.1 p1.2.1 p1.2.2 := by
      rw [coe_mem_orrCircleSet_iff, hb1', ha1', h0]
      simp
    rw [hp1_eq, hbase_eq, CircleGeometry.coe_mem_miquelianBaseCircle_iff] at this
    exact hα this
  have hr_mem : p1.1 / δ ∈ F := by
    rw [CircleGeometry.mem_miquelianSubfield_iff, map_div₀, hσlam1', hσδ, neg_div_neg_eq]
  let r : Fˣ := Units.mk0 ⟨p1.1 / δ, hr_mem⟩ (fun h ↦
    hlam1'_ne (div_eq_zero_iff.mp (congrArg Subtype.val h) |>.resolve_right hδ0))
  have hr_mul : (r.1 : K) * δ = p1.1 := div_mul_cancel₀ p1.1 hδ0
  -- Scale $(p_1, p_2)$ by $r^{-1} \in F^\times$ so circle 1 has parameters $(\delta, 0, 0)$.
  let q2_lam : K := (r⁻¹.1 : K) * p2.1
  let q2_a : F := r⁻¹ * p2.2.1
  let q2_b : F := r⁻¹ * p2.2.2
  have hq2_set : orrCircleSet σ q2_lam q2_a q2_b = orrCircleSet σ p2.1 p2.2.1 p2.2.2 := by
    ext z
    cases z with
    | infty =>
      simp only [infty_mem_orrCircleSet_iff, q2_b, mul_eq_zero, Units.ne_zero, false_or]
    | coe x =>
      simp only [coe_mem_orrCircleSet_iff, q2_lam, q2_a, q2_b]
      push_cast
      have hσr : σ (r.1 : K) = (r.1 : K) := CircleGeometry.mem_miquelianSubfield_iff.mp r.1.2
      rw [map_mul, map_inv₀, hσr]
      set c : K := (r.1 : K)⁻¹
      have hc0 : c ≠ 0 := inv_ne_zero (fun h ↦ r.ne_zero (Subtype.ext h))
      have hfac : c * (p2.2.2 : K) * x * σ x - c * σ p2.1 * x -
          c * p2.1 * σ x - c * (p2.2.1 : K) =
          c * ((p2.2.2 : K) * x * σ x - σ p2.1 * x - p2.1 * σ x - (p2.2.1 : K)) := by ring
      rw [hfac, mul_eq_zero]
      exact or_iff_right hc0
  obtain ⟨NdetF, hNdetF, hdisc_act⟩ :=
    orrDiscriminant_actParam hσ.2 hfourK G lam₁ a₁ b₁ lam₂ a₂ b₂
  have hdisc_scale : orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b =
      (r⁻¹.1 ^ 2) ^ 2 * orrDiscriminant σ hσ.2 p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 := by
    ext
    have hp1_eq_r : p1.1 = (r.1 : K) * δ := hr_mul.symm
    have hσr : σ (r.1 : K) = (r.1 : K) := CircleGeometry.mem_miquelianSubfield_iff.mp r.1.2
    rw [ha1', hb1', hp1_eq_r]
    rw [Subring.coe_mul, SubmonoidClass.coe_pow, orrDiscriminant_val, orrDiscriminant_val]
    dsimp only [q2_lam, q2_a, q2_b]
    push_cast
    simp only [zero_mul, mul_zero, add_zero, map_mul, map_inv₀, hσr]
    have hr0K : (r.1 : K) ≠ 0 := fun h ↦ r.ne_zero (Subtype.ext h)
    field_simp [hr0K]
  -- Relate the intersection cardinality and discriminant back to $(C_1, C_2)$.
  let cF : F := r⁻¹.1 ^ 2 * NdetF
  have hcF0 : cF ≠ 0 := mul_ne_zero (pow_ne_zero 2 (Units.ne_zero r⁻¹)) hNdetF
  have hdisc_rel : orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b =
      cF ^ 2 * orrDiscriminant σ hσ.2 lam₁ a₁ b₁ lam₂ a₂ b₂ := by
    rw [hdisc_scale, hdisc_act]
    dsimp only [cF]
    ring
  have hinter_ncard : (orrCircleSet σ lam₁ a₁ b₁ ∩ orrCircleSet σ lam₂ a₂ b₂).ncard =
      (orrCircleSet σ δ 0 0 ∩ orrCircleSet σ q2_lam q2_a q2_b).ncard := by
    have himg_inter : CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G) ''
        (orrCircleSet σ lam₁ a₁ b₁ ∩ orrCircleSet σ lam₂ a₂ b₂) =
        orrCircleSet σ δ 0 0 ∩ orrCircleSet σ q2_lam q2_a q2_b := by
      rw [Set.image_inter (CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G)).injective,
        hg_img, hp2_img, hq2_set]
    rw [← himg_inter, Set.ncard_image_of_injective _
      (CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G)).injective]
  have hne' : orrCircleSet σ δ 0 0 ≠ orrCircleSet σ q2_lam q2_a q2_b := by
    intro heq
    apply hne
    apply Set.image_injective.mpr
      (CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G)).injective
    rw [hg_img, hp2_img, ← hq2_set]
    exact heq
  -- Directly intersect $C(\delta, 0, 0) = \mathbb{P}^1(F)$ with
  -- $C(q_{2,\lambda}, q_{2,a}, q_{2,b})$.
  let u : F := ⟨(q2_lam + σ q2_lam) / 2, by
    rw [CircleGeometry.mem_miquelianSubfield_iff]
    simp only [map_div₀, map_add, hσσ, map_ofNat]
    ring⟩
  let v : F := ⟨(q2_lam - σ q2_lam) / (2 * δ), by
    rw [CircleGeometry.mem_miquelianSubfield_iff]
    simp only [map_div₀, map_sub, map_mul, map_ofNat, hσσ, hσδ]
    field_simp [htwoK, hδ0]; ring⟩
  have huσ : σ (u : K) = (u : K) := u.2
  have hvσ : σ (v : K) = (v : K) := v.2
  have hq2_decomp : q2_lam = (u : K) + (v : K) * δ := by
    dsimp only [u, v]
    field_simp [htwoK, hδ0]
    ring
  have hσq2_decomp : σ q2_lam = (u : K) - (v : K) * δ := by
    calc σ q2_lam = σ ((u : K) + (v : K) * δ) := congrArg σ hq2_decomp
      _ = (u : K) - (v : K) * δ := by simp only [map_add, map_mul, huσ, hvσ, hσδ]; ring
  clear_value u v q2_lam q2_a q2_b p1 p2
  rw [hinter_ncard]
  -- Transfer the three equivalences across the nonzero square factor $c_F^2$.
  have hsq_iff : (∃ s : F, s ≠ 0 ∧ orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b = s ^ 2) ↔
      (∃ s : F, s ≠ 0 ∧ orrDiscriminant σ hσ.2 lam₁ a₁ b₁ lam₂ a₂ b₂ = s ^ 2) := by
    rw [hdisc_rel]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs0, hs⟩
      refine ⟨s / cF, div_ne_zero hs0 hcF0, ?_⟩
      rw [div_pow, eq_div_iff (pow_ne_zero 2 hcF0), mul_comm, hs]
    · rintro ⟨s, hs0, hs⟩
      refine ⟨cF * s, mul_ne_zero hcF0 hs0, ?_⟩
      rw [hs]
      dsimp only [cF]
      ring
  have hzero_iff : orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b = 0 ↔
      orrDiscriminant σ hσ.2 lam₁ a₁ b₁ lam₂ a₂ b₂ = 0 := by
    rw [hdisc_rel, mul_eq_zero]
    exact or_iff_right (pow_ne_zero 2 hcF0)
  have hnonsq_iff : ¬ IsSquare (orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b) ↔
      ¬ IsSquare (orrDiscriminant σ hσ.2 lam₁ a₁ b₁ lam₂ a₂ b₂) := by
    rw [hdisc_rel]
    refine not_iff_not.mpr ⟨?_, ?_⟩
    · rintro ⟨s, hs⟩
      refine ⟨s / cF, ?_⟩
      rw [← sq (s / cF), div_pow, sq s, ← hs, mul_div_cancel_left₀ _ (pow_ne_zero 2 hcF0)]
    · rintro ⟨s, hs⟩
      refine ⟨cF * s, ?_⟩
      rw [hs, sq]
      exact mul_mul_mul_comm cF cF s s
  rw [← hsq_iff, ← hzero_iff, ← hnonsq_iff]
  by_cases hqb0 : q2_b = 0
  · -- Case $q_{2,b} = 0$: $\infty$ lies in both circles, and finite intersections solve
    -- $-2 u x - q_{2,a} = 0$ in $F$.
    have hqb0K : (q2_b : K) = 0 := congrArg Subtype.val hqb0
    have hdisc_b0 : orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b = u ^ 2 * η := by
      ext
      rw [orrDiscriminant_val, hqb0K, hσq2_decomp, hq2_decomp]
      dsimp only [η]
      simp only [ZeroMemClass.coe_zero, mul_zero, add_zero, hσδ]
      field_simp [hfourK]
      push_cast
      ring
    by_cases hu0 : u = 0
    · have hu0K : (u : K) = 0 := congrArg Subtype.val hu0
      have ha0 : q2_a ≠ 0 := by
        intro ha
        have haK : (q2_a : K) = 0 := congrArg Subtype.val ha
        have hv0K : (v : K) ≠ 0 := by
          intro hv0
          have hq2_zero : q2_lam = 0 := by rw [hq2_decomp, hu0K, hv0, zero_mul, add_zero]
          have huniv : orrCircleSet σ q2_lam q2_a q2_b = Set.univ := by
            ext w
            cases w with
            | infty => simp [hqb0]
            | coe c => simp [hq2_zero, haK, hqb0K, coe_mem_orrCircleSet_iff]
          obtain ⟨g₂, hg₂⟩ := orrCircleSet_isMiquelianCircle hσ hd₂
          have hsurj : CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G * g₂) ''
              CircleGeometry.miquelianBaseCircle σ = Set.univ := by
            rw [map_mul, Equiv.Perm.coe_mul, Set.image_comp, ← hg₂, hp2_img, ← hq2_set, huniv]
          have hbase_univ : CircleGeometry.miquelianBaseCircle σ = Set.univ := by
            have hinj :=
              (CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G * g₂)).injective
            ext w
            refine ⟨fun _ ↦ Set.mem_univ w, fun _ ↦ ?_⟩
            have hmem : CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G * g₂) w ∈
                CircleGeometry.pglToPermHom K (Matrix.ProjGenLinGroup.mk G * g₂) ''
                  CircleGeometry.miquelianBaseCircle σ := by
              rw [hsurj]; exact Set.mem_univ _
            rcases hmem with ⟨w', hw', hww'⟩
            exact hinj hww' ▸ hw'
          have hα_in : ((α : K) : OnePoint K) ∈ CircleGeometry.miquelianBaseCircle σ := by
            rw [hbase_univ]; exact Set.mem_univ _
          exact hα (CircleGeometry.coe_mem_miquelianBaseCircle_iff.mp hα_in)
        apply hne'
        ext z
        cases z with
        | infty => simp [hqb0]
        | coe x =>
          rw [coe_mem_orrCircleSet_iff, coe_mem_orrCircleSet_iff, hqb0K, haK, hσq2_decomp,
            hq2_decomp, hu0K]
          simp only [ZeroMemClass.coe_zero, zero_mul, zero_add, zero_sub, sub_zero, hσδ,
            neg_mul, neg_neg]
          have hv_fac : (v : K) * (δ * x - δ * σ x) = (v : K) * δ * x - (v : K) * δ * σ x := by
            simp only [mul_sub, mul_assoc]
          refine ⟨fun h ↦ by rw [← hv_fac, h, mul_zero],
            fun h ↦ (mul_eq_zero.mp (hv_fac.trans h)).resolve_left hv0K⟩
      have hinter_eq : orrCircleSet σ δ 0 0 ∩ orrCircleSet σ q2_lam q2_a q2_b = {∞} := by
        ext z
        cases z with
        | infty => simp [hqb0]
        | coe x =>
          simp only [Set.mem_inter_iff, coe_mem_orrCircleSet_iff, Set.mem_singleton_iff,
            OnePoint.coe_ne_infty, iff_false, not_and]
          intro h1 h2
          rw [hqb0K, hσq2_decomp, hq2_decomp, hu0K] at h2
          simp only [ZeroMemClass.coe_zero, zero_mul, zero_add, zero_sub, sub_zero, hσδ,
            neg_mul, neg_neg] at h1 h2
          have h2' : (q2_a : K) = 0 := by
            calc (q2_a : K) = (v : K) * (δ * x - δ * σ x) -
                  ((v : K) * δ * x - (v : K) * δ * σ x - (q2_a : K)) := by ring
              _ = (v : K) * 0 - 0 := by rw [h1, h2]
              _ = 0 := by ring
          exact ha0 (Subtype.ext h2')
      refine ⟨?_, ?_, ?_⟩
      · rw [hinter_eq, Set.ncard_singleton, hdisc_b0, hu0]
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
        exact ⟨fun h ↦ absurd h (by decide), fun ⟨s, hs0, hs⟩ ↦
          absurd (eq_zero_of_pow_eq_zero hs.symm) hs0⟩
      · rw [hinter_eq, Set.ncard_singleton, hdisc_b0, hu0]
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
      · rw [hinter_eq, Set.ncard_singleton, hdisc_b0, hu0]
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
        exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd (⟨0, by simp⟩ : IsSquare (0 : F)) h⟩
    · let x₀ : F := -q2_a / (2 * u)
      have htwo_u : (2 : F) * u ≠ 0 := mul_ne_zero htwoF hu0
      have hinter_eq : orrCircleSet σ δ 0 0 ∩ orrCircleSet σ q2_lam q2_a q2_b =
          {∞, ((x₀ : K) : OnePoint K)} := by
        ext z
        cases z with
        | infty => simp [hqb0]
        | coe x =>
          simp only [Set.mem_inter_iff, coe_mem_orrCircleSet_iff, Set.mem_insert_iff,
            OnePoint.coe_ne_infty, Set.mem_singleton_iff, OnePoint.coe_eq_coe, false_or]
          rw [hqb0K, hσq2_decomp, hq2_decomp]
          simp only [ZeroMemClass.coe_zero, zero_mul, sub_zero, hσδ, neg_mul]
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
          · have hσx : σ x = x :=
              (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1)).resolve_left hδ0)).symm
            rw [hσx] at h2
            have hxF : x ∈ F := hσx
            have heqF : (⟨x, hxF⟩ : F) = x₀ := by
              dsimp only [x₀]
              rw [eq_div_iff htwo_u]
              ext
              have h2' : x * (2 * (u : K)) = -(q2_a : K) := by
                calc x * (2 * (u : K)) =
                      -(0 - ((u : K) - (v : K) * δ) * x -
                        ((u : K) + (v : K) * δ) * x - (q2_a : K)) - (q2_a : K) := by ring
                  _ = -0 - (q2_a : K) := by rw [h2]
                  _ = -(q2_a : K) := by ring
              push_cast
              exact h2'
            exact congrArg Subtype.val heqF
          · subst h
            have hx₀σ : σ (x₀ : K) = (x₀ : K) := x₀.2
            refine ⟨by rw [hx₀σ]; ring, ?_⟩
            rw [hx₀σ]
            have hmul : (2 : F) * u * x₀ = -q2_a := mul_div_cancel₀ _ htwo_u
            have hmulK : (2 : K) * (u : K) * (x₀ : K) = -(q2_a : K) := congrArg Subtype.val hmul
            calc (0 : K) - ((u : K) - (v : K) * δ) * (x₀ : K) -
                  ((u : K) + (v : K) * δ) * (x₀ : K) - (q2_a : K)
              _ = -((2 : K) * (u : K) * (x₀ : K) + (q2_a : K)) := by ring
              _ = 0 := by rw [hmulK, neg_add_cancel, neg_zero]
      have hne_pair : (∞ : OnePoint K) ≠ ((x₀ : K) : OnePoint K) := OnePoint.infty_ne_coe _
      have hdisc_nonsq : ¬ IsSquare (orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b) := by
        rw [hdisc_b0]
        rintro ⟨s, hs⟩
        apply hη_nonsq
        refine ⟨s / u, ?_⟩
        rw [← sq (s / u), div_pow, sq s, ← hs, mul_comm (u ^ 2),
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hu0)]
      refine ⟨?_, ?_, ?_⟩
      · rw [hinter_eq, Set.ncard_pair hne_pair]
        exact ⟨fun h ↦ absurd h (by decide), fun ⟨s, _, hs⟩ ↦
          absurd ⟨s, by rw [← sq s]; exact hs⟩ hdisc_nonsq⟩
      · rw [hinter_eq, Set.ncard_pair hne_pair]
        exact ⟨fun h ↦ absurd h (by decide), fun h0 ↦
          absurd (⟨0, by rw [h0]; ring⟩ : IsSquare (orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b))
            hdisc_nonsq⟩
      · rw [hinter_eq, Set.ncard_pair hne_pair]
        exact ⟨fun _ ↦ hdisc_nonsq, fun _ ↦ rfl⟩
  · -- Case $q_{2,b} \neq 0$: $\infty \notin D$, and $x \in C(\delta,0,0) \cap D$ iff $x \in F$ and
    -- $(q_{2,b} x - u)^2 = u^2 + q_{2,a} q_{2,b}$ in $F$.
    let disc : F := u ^ 2 + q2_a * q2_b
    have hdisc_b_ne : orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b = η * disc := by
      ext
      rw [orrDiscriminant_val, hσq2_decomp, hq2_decomp]
      simp only [ZeroMemClass.coe_zero, zero_mul, mul_zero, add_zero, hσδ]
      dsimp only [η, disc]
      push_cast
      field_simp [hfourK]
      ring
    -- Bijection between `orrCircleSet σ δ 0 0 ∩ orrCircleSet σ q2_lam q2_a q2_b` and
    -- `{ y : F | y ^ 2 = disc }`.
    let solMap : (↑(orrCircleSet σ δ 0 0 ∩ orrCircleSet σ q2_lam q2_a q2_b)) →
        ({ y : F | y ^ 2 = disc } : Set F) := fun ⟨z, hz1, hz2⟩ ↦
      match z with
      | ∞ => absurd hz2 hqb0
      | (x : K) =>
        have hxF : x ∈ F := by
          rw [hbase_eq, CircleGeometry.coe_mem_miquelianBaseCircle_iff] at hz1
          exact hz1
        ⟨q2_b * ⟨x, hxF⟩ - u, by
          have hxFσ : σ x = x := hxF
          rw [coe_mem_orrCircleSet_iff, hσq2_decomp, hq2_decomp, hxFσ] at hz2
          rw [Set.mem_ofPred_eq]
          ext
          dsimp only [disc]
          push_cast
          linear_combination (q2_b : K) * hz2⟩
    have hsol_bij : Function.Bijective solMap := by
      refine ⟨fun ⟨z₁, hz1₁, hz2₁⟩ ⟨z₂, hz1₂, hz2₂⟩ heq ↦ ?_, fun y ↦ ?_⟩
      · cases z₁ with
        | infty => exact absurd hz2₁ hqb0
        | coe x₁ =>
          cases z₂ with
          | infty => exact absurd hz2₂ hqb0
          | coe x₂ =>
            have hval : q2_b * ⟨x₁, by
                rw [hbase_eq, CircleGeometry.coe_mem_miquelianBaseCircle_iff] at hz1₁
                exact hz1₁⟩ - u =
              q2_b * ⟨x₂, by
                rw [hbase_eq, CircleGeometry.coe_mem_miquelianBaseCircle_iff] at hz1₂
                exact hz1₂⟩ - u := congrArg Subtype.val heq
            have hmul_eq := sub_left_inj.mp hval
            have hx_eq : x₁ = x₂ := congrArg Subtype.val (mul_left_cancel₀ hqb0 hmul_eq)
            subst hx_eq
            rfl
      · let xF : F := (y.1 + u) / q2_b
        have hx1 : ((xF : K) : OnePoint K) ∈ orrCircleSet σ δ 0 0 := by
          rw [hbase_eq, CircleGeometry.coe_mem_miquelianBaseCircle_iff]; exact xF.2
        have hx2 : ((xF : K) : OnePoint K) ∈ orrCircleSet σ q2_lam q2_a q2_b := by
          set xK : K := (xF : K)
          have hxKσ : σ xK = xK := xF.2
          rw [coe_mem_orrCircleSet_iff, hσq2_decomp, hq2_decomp, hxKσ]
          have hy2 : (y.1 : K) ^ 2 = (u : K) ^ 2 + (q2_a : K) * (q2_b : K) :=
            congrArg Subtype.val y.2
          have hqbK : (q2_b : K) ≠ 0 := fun h ↦ hqb0 (Subtype.ext h)
          have hxK_val : xK = ((y.1 : K) + (u : K)) / (q2_b : K) := rfl
          rw [hxK_val]
          apply mul_left_cancel₀ hqbK
          have hdiv_cancel : (q2_b : K) * (((y.1 : K) + (u : K)) / (q2_b : K)) =
              (y.1 : K) + (u : K) := mul_div_cancel₀ _ hqbK
          calc (q2_b : K) * ((q2_b : K) * (((y.1 : K) + (u : K)) / (q2_b : K)) *
                  (((y.1 : K) + (u : K)) / (q2_b : K)) -
                ((u : K) - (v : K) * δ) * (((y.1 : K) + (u : K)) / (q2_b : K)) -
                ((u : K) + (v : K) * δ) * (((y.1 : K) + (u : K)) / (q2_b : K)) - (q2_a : K))
            _ = ((q2_b : K) * (((y.1 : K) + (u : K)) / (q2_b : K))) ^ 2 -
                  2 * (u : K) * ((q2_b : K) * (((y.1 : K) + (u : K)) / (q2_b : K))) -
                  (q2_a : K) * (q2_b : K) := by ring
            _ = ((y.1 : K) + (u : K)) ^ 2 - 2 * (u : K) * ((y.1 : K) + (u : K)) -
                  (q2_a : K) * (q2_b : K) := by rw [hdiv_cancel]
            _ = (y.1 : K) ^ 2 - ((u : K) ^ 2 + (q2_a : K) * (q2_b : K)) := by ring
            _ = 0 := sub_eq_zero.mpr hy2
            _ = (q2_b : K) * 0 := (mul_zero _).symm
        refine ⟨⟨((xF : K) : OnePoint K), hx1, hx2⟩, Subtype.ext ?_⟩
        dsimp only [solMap, xF]
        rw [mul_div_cancel₀ _ hqb0, add_sub_cancel_right]
    have hncard_sol : (orrCircleSet σ δ 0 0 ∩ orrCircleSet σ q2_lam q2_a q2_b).ncard =
        ({ y : F | y ^ 2 = disc } : Set F).ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
        Nat.card_congr (Equiv.ofBijective solMap hsol_bij)]
    rw [hncard_sol]
    by_cases hdisc0 : disc = 0
    · have hcard1 : ({ y : F | y ^ 2 = disc } : Set F).ncard = 1 := by
        have heq : ({ y : F | y ^ 2 = disc } : Set F) = {0} := by
          ext y; simp [hdisc0]
        rw [heq, Set.ncard_singleton]
      have hΔ0 : orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b = 0 := by
        rw [hdisc_b_ne, hdisc0, mul_zero]
      rw [hcard1, hΔ0]
      refine ⟨⟨by omega, fun ⟨s, hs0, hs⟩ ↦ False.elim (hs0 (eq_zero_of_pow_eq_zero hs.symm))⟩,
        ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
        ⟨by omega, fun h ↦ False.elim (h ⟨0, by simp⟩)⟩⟩
    · by_cases hdisc_sq : IsSquare disc
      · obtain ⟨s, hs⟩ := hdisc_sq
        have hs0 : s ≠ 0 := fun h ↦ hdisc0 (by rw [hs, h, mul_zero])
        have hs_ne_neg : s ≠ -s := fun h ↦ by
          have h2s : (2 : F) * s = 0 := by linear_combination h
          exact (mul_eq_zero.mp h2s).elim htwoF hs0
        have hcard2 : ({ y : F | y ^ 2 = disc } : Set F).ncard = 2 := by
          have heq : ({ y : F | y ^ 2 = disc } : Set F) = {s, -s} := by
            ext y
            simp only [Set.mem_ofPred_eq, hs, ← sq, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact sq_eq_sq_iff_eq_or_eq_neg
          rw [heq, Set.ncard_pair hs_ne_neg]
        have hΔ_nonsq : ¬ IsSquare (orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b) := by
          rw [hdisc_b_ne, hs, ← sq]
          rintro ⟨t, ht⟩
          rw [← sq] at ht
          apply hη_nonsq
          refine ⟨t / s, ?_⟩
          rw [← sq, div_pow, ← ht, mul_div_cancel_right₀ _ (pow_ne_zero 2 hs0)]
        rw [hcard2]
        refine ⟨⟨fun h ↦ absurd h (by decide),
            fun ⟨t, _, ht⟩ ↦ False.elim (hΔ_nonsq ⟨t, by rw [← sq]; exact ht⟩)⟩,
          ⟨fun h ↦ absurd h (by decide),
            fun h0 ↦ False.elim (hΔ_nonsq ⟨0, by rw [h0]; ring⟩)⟩,
          ⟨fun _ ↦ hΔ_nonsq, fun _ ↦ rfl⟩⟩
      · have hcard0 : ({ y : F | y ^ 2 = disc } : Set F).ncard = 0 := by
          have heq : ({ y : F | y ^ 2 = disc } : Set F) = ∅ := by
            ext y
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hy; exact hdisc_sq ⟨y, by rw [← sq, hy]⟩
          rw [heq, Set.ncard_empty]
        obtain ⟨t, ht0, ht⟩ := hnonsq_mul η disc hη_nonsq hdisc_sq
        have hΔ_sq : orrDiscriminant σ hσ.2 δ 0 0 q2_lam q2_a q2_b = t ^ 2 :=
          hdisc_b_ne.trans ht
        rw [hcard0, hΔ_sq]
        refine ⟨⟨fun _ ↦ ⟨t, ht0, rfl⟩, fun _ ↦ rfl⟩,
          ⟨fun h ↦ absurd h (by decide), fun h0 ↦ False.elim (ht0 (eq_zero_of_pow_eq_zero h0))⟩,
          ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim (h ⟨t, sq t⟩)⟩⟩

end OrrDiscriminant

end Papers.arxiv_2610_05514
