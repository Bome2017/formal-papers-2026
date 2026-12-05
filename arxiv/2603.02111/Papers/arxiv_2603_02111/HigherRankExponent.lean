module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Horizontal Kakeya maximal operators in finite Heisenberg groups: Exact
   exponents and applications", arXiv:2603.02111, https://arxiv.org/abs/2603.02111. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02111.Defs
public import PaperLib.Combinatorics.FiniteFieldIncidence.KakeyaMaximal

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Rank Horizontal Kakeya Exponents in $\mathbb{H}_n(\mathbb{F}_q)$

This module formalizes Section 7 and Theorem `thm:exact_Hn` (`\eqref{eq:An}`) of Pham, Pinamonti,
Tran, and Xue (`arXiv:2603.02111`):

1. Projective direction cardinality bounds (`\eqref{size-P^{2n-1}}`, `\eqref{eq:Psize}`) and the
   higher-rank projection/domination principle (`lem:Hn_domination`).
2. Instantiation of the Ellenberg–Oberlin–Tao Kakeya maximal bound (`thm:EOT_lines`) at dimension
   `d = 2 * n` and the resulting higher-rank diagonal inequality (`lem:Hn_diagonal`),
   together with the uniform-over-line-families bound for `horizLineOpN`.
3. Mixed-norm upper bounds (`lem:Hn_upper_1`–`lem:Hn_upper_5`) for all `1 ≤ u, v ≤ ∞`.
4. Matching lower bounds (`lem:Hn_lower_1`–`lem:Hn_lower_3`) under standard Lean axioms and the
   exact exponent theorem `thm_exact_Hn`.

The cardinality, domination, and lower-bound results hold under standard Lean axioms; the
higher-rank diagonal estimate, upper bounds, and `thm_exact_Hn` additionally invoke
`FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal`.

## Source correspondence

* `Submitted_version.tex` (`arXiv:2603.02111v2`): Theorem 1.5 (Eq. (7)) and Section 7 (Lemmas
  7.1, 7.3–7.11, and Theorem 7.2).
-/

public section

namespace Papers.arxiv_2603_02111

open MeasureTheory
open scoped ENNReal Papers.arxiv_2603_02111

universe u_f

/-! ### 1. Projective Cardinality and Planar Domination in Rank `n` -/

section Domination

/-- Projective space cardinality formula `|ℙ^{2n-1}(F)| = (q^{2n} - 1) / (q - 1)`
(`\eqref{size-P^{2n-1}}`). -/
theorem card_horizDir_eq_div {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    Fintype.card (HorizDir F n) = (Fintype.card F ^ (2 * n) - 1) / (Fintype.card F - 1) := by
  have hpos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt (Fintype.one_lt_card (α := F))
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (card_horizDir_mul_pred n)

/-- Two-sided cardinality bounds `q^{2n-1} ≤ |ℙ^{2n-1}(F)| ≤ 2 q^{2n-1}` (`\eqref{eq:Psize}`). -/
theorem card_horizDir_bounds {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card F ^ (2 * n - 1) ≤ Fintype.card (HorizDir F n) ∧
      Fintype.card (HorizDir F n) ≤ 2 * Fintype.card F ^ (2 * n - 1) :=
  ⟨le_card_horizDir hn, card_horizDir_le hn⟩

/-- Canonical `F`-linear equivalence `((Fin n → F) × (Fin n → F)) ≃ₗ[F] (Fin (2 * n) → F)`. -/
def prodFinLinearEquivFin2n (F : Type*) [Semiring F] (n : ℕ) :
    ((Fin n → F) × (Fin n → F)) ≃ₗ[F] (Fin (2 * n) → F) where
  toFun v i := if h : i.1 < n then v.1 ⟨i.1, h⟩ else v.2 ⟨i.1 - n, by omega⟩
  invFun z := (fun i ↦ z ⟨i.1, by omega⟩, fun i ↦ z ⟨n + i.1, by omega⟩)
  left_inv v := by
    ext i
    · simp
    · dsimp only; split_ifs with h
      · omega
      · exact congrArg v.2 (Fin.ext (by simp))
  right_inv z := by
    ext i; dsimp only; split_ifs with h
    · rfl
    · exact congrArg z (Fin.ext (by dsimp only; omega))
  map_add' v w := by
    ext i; simp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' c v := by
    ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl

@[simp] theorem prodFinLinearEquivFin2n_apply {F : Type*} [Semiring F] {n : ℕ}
    (v : (Fin n → F) × (Fin n → F)) (i : Fin (2 * n)) :
    prodFinLinearEquivFin2n F n v i =
      if h : i.1 < n then v.1 ⟨i.1, h⟩ else v.2 ⟨i.1 - n, by omega⟩ := by
  rw [prodFinLinearEquivFin2n]; rfl

@[simp] theorem prodFinLinearEquivFin2n_symm_fst {F : Type*} [Semiring F] {n : ℕ}
    (z : Fin (2 * n) → F) (i : Fin n) :
    ((prodFinLinearEquivFin2n F n).symm z).1 i = z ⟨i.1, by omega⟩ := by
  rw [prodFinLinearEquivFin2n]; rfl

@[simp] theorem prodFinLinearEquivFin2n_symm_snd {F : Type*} [Semiring F] {n : ℕ}
    (z : Fin (2 * n) → F) (i : Fin n) :
    ((prodFinLinearEquivFin2n F n).symm z).2 i = z ⟨n + i.1, by omega⟩ := by
  rw [prodFinLinearEquivFin2n]; rfl

/-- Projective horizontal direction equivalence
`HorizDir F n ≃ Projectivization F (Fin (2 * n) → F)` induced by `prodFinLinearEquivFin2n`. -/
def horizDirEquivFin2n {F : Type*} [Field F] {n : ℕ} :
    HorizDir F n ≃ Projectivization F (Fin (2 * n) → F) where
  toFun := Projectivization.map (prodFinLinearEquivFin2n F n).toLinearMap
    (prodFinLinearEquivFin2n F n).injective
  invFun := Projectivization.map (prodFinLinearEquivFin2n F n).symm.toLinearMap
    (prodFinLinearEquivFin2n F n).symm.injective
  left_inv d := by
    induction d using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    congr 1; exact (prodFinLinearEquivFin2n F n).symm_apply_apply v
  right_inv d := by
    induction d using Projectivization.ind with | h z hz =>
    rw [Projectivization.map_mk, Projectivization.map_mk]
    congr 1; exact (prodFinLinearEquivFin2n F n).apply_symm_apply z

@[simp] theorem horizDirEquivFin2n_mk {F : Type*} [Field F] {n : ℕ}
    (v : (Fin n → F) × (Fin n → F)) (hv : v ≠ 0) :
    horizDirEquivFin2n (Projectivization.mk F v hv) =
      Projectivization.mk F (prodFinLinearEquivFin2n F n v)
        (map_zero (prodFinLinearEquivFin2n F n) ▸
          (prodFinLinearEquivFin2n F n).injective.ne hv) := by
  rw [horizDirEquivFin2n]; rfl

@[simp] theorem horizDirEquivFin2n_symm_mk {F : Type*} [Field F] {n : ℕ}
    (z : Fin (2 * n) → F) (hz : z ≠ 0) :
    horizDirEquivFin2n.symm (Projectivization.mk F z hz) =
      Projectivization.mk F ((prodFinLinearEquivFin2n F n).symm z)
        (map_zero (prodFinLinearEquivFin2n F n).symm ▸
          (prodFinLinearEquivFin2n F n).symm.injective.ne hz) := by
  rw [horizDirEquivFin2n]; rfl

/-- Fiberwise `ℓ^u` aggregation `G(x, y)` on `Fin (2 * n) → F` associated to
`F_fun : SymplecticHeisenberg F n → ℂ` (`lem:Hn_domination`). -/
noncomputable def fiberAggNormN {F : Type*} [Field F] [Fintype F] {n : ℕ} (u : ℝ≥0∞)
    (F_fun : SymplecticHeisenberg F n → ℂ) (z : Fin (2 * n) → F) : ℝ :=
  let xy := (prodFinLinearEquivFin2n F n).symm z
  finiteLpNorm u (fun t : F ↦ F_fun ⟨xy.1, xy.2, t⟩)

theorem fiberAggNormN_def {F : Type*} [Field F] [Fintype F] {n : ℕ} (u : ℝ≥0∞)
    (F_fun : SymplecticHeisenberg F n → ℂ) (z : Fin (2 * n) → F) :
    fiberAggNormN u F_fun z =
      finiteLpNorm u (fun t : F ↦
        F_fun ⟨((prodFinLinearEquivFin2n F n).symm z).1,
          ((prodFinLinearEquivFin2n F n).symm z).2, t⟩) := by
  rw [fiberAggNormN]

@[simp] theorem fiberAggNormN_nonneg {F : Type*} [Field F] [Fintype F] {n : ℕ} (u : ℝ≥0∞)
    (F_fun : SymplecticHeisenberg F n → ℂ) (z : Fin (2 * n) → F) :
    0 ≤ fiberAggNormN u F_fun z := by
  rw [fiberAggNormN_def]; exact finiteLpNorm_nonneg _ _

theorem fiberAggNormN_eq_sum_rpow {F : Type*} [Field F] [Fintype F] {n : ℕ} {u : ℝ≥0∞}
    (hu0 : u ≠ 0) (hut : u ≠ ∞) (F_fun : SymplecticHeisenberg F n → ℂ) (z : Fin (2 * n) → F) :
    fiberAggNormN u F_fun z =
      (∑ t : F, ‖F_fun ⟨((prodFinLinearEquivFin2n F n).symm z).1,
        ((prodFinLinearEquivFin2n F n).symm z).2, t⟩‖ ^ u.toReal) ^ (1 / u.toReal) := by
  rw [fiberAggNormN_def, finiteLpNorm_eq_sum_rpow hu0 hut]

theorem fiberAggNormN_eq_iSup {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (F_fun : SymplecticHeisenberg F n → ℂ) (z : Fin (2 * n) → F) :
    fiberAggNormN ∞ F_fun z =
      ⨆ t : F, ‖F_fun ⟨((prodFinLinearEquivFin2n F n).symm z).1,
        ((prodFinLinearEquivFin2n F n).symm z).2, t⟩‖ := by
  rw [fiberAggNormN_def, finiteLpNorm_top_eq_iSup]

private lemma finiteLpNorm_comp_equiv {α β E : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup E] (e : α ≃ β) {p : ℝ≥0∞} (hp : 1 ≤ p) (g : β → E) :
    finiteLpNorm p (g ∘ e) = finiteLpNorm p g := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp_rw [finiteLpNorm_top_eq_iSup, Function.comp_apply]
    exact e.surjective.iSup_comp fun b ↦ ‖g b‖
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [finiteLpNorm_eq_sum_rpow hp0 hp_top, finiteLpNorm_eq_sum_rpow hp0 hp_top]
    congr 1
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma norm_apply_le_finiteLpNorm {α E : Type*} [Fintype α] [NormedAddCommGroup E]
    {u : ℝ≥0∞} (hu : 1 ≤ u) (g : α → E) (x : α) : ‖g x‖ ≤ finiteLpNorm u g := by
  rcases eq_or_ne u ∞ with rfl | hu_top
  · exact norm_apply_le_finiteLpNorm_top g x
  · have hu0 : u ≠ 0 := (zero_lt_one.trans_le hu).ne'
    have hupos : 0 < u.toReal := ENNReal.toReal_pos hu0 hu_top
    have hle : ‖g x‖ ^ u.toReal ≤ finiteLpNorm u g ^ u.toReal := by
      rw [finiteLpNorm_rpow_eq_sum hu0 hu_top]
      exact Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (Finset.mem_univ x)
    exact (Real.rpow_le_rpow_iff (norm_nonneg _) (finiteLpNorm_nonneg u g) hupos).1 hle

/-- Norm preservation `‖G‖_{ℓ^u(F^{2n})} = ‖F‖_{ℓ^u(H_n(F))}` (`lem:Hn_domination`). -/
theorem finiteLpNorm_fiberAggNormN {F : Type*} [Field F] [Fintype F] {n : ℕ} {u : ℝ≥0∞}
    (hu : 1 ≤ u) (F_fun : SymplecticHeisenberg F n → ℂ) :
    finiteLpNorm u (fiberAggNormN u F_fun) = finiteLpNorm u F_fun := by
  let eH : (Fin (2 * n) → F) × F ≃ SymplecticHeisenberg F n :=
    { toFun := fun ⟨z, t⟩ ↦
        ⟨((prodFinLinearEquivFin2n F n).symm z).1,
          ((prodFinLinearEquivFin2n F n).symm z).2, t⟩
      invFun := fun p ↦ (prodFinLinearEquivFin2n F n (p.x, p.y), p.t)
      left_inv := fun ⟨z, t⟩ ↦ by simp
      right_inv := fun p ↦ by ext i <;> simp }
  calc finiteLpNorm u (fiberAggNormN u F_fun)
      = finiteLpNorm u (fun z ↦ finiteLpNorm u (fun t : F ↦ F_fun (eH (z, t)))) := rfl
    _ = finiteLpNorm u (fun p : (Fin (2 * n) → F) × F ↦ F_fun (eH p)) :=
        finiteLpNorm_prod hu (fun p ↦ F_fun (eH p))
    _ = finiteLpNorm u F_fun := finiteLpNorm_comp_equiv eH hu F_fun

/-- Higher-rank planar domination `M_{H_n} F([v]) ≤ M_{2n} G([v])` (`lem:Hn_domination`). -/
theorem lem_Hn_domination {F : Type*} [Field F] [Fintype F] {n : ℕ} {u : ℝ≥0∞}
    (hu : 1 ≤ u) (F_fun : SymplecticHeisenberg F n → ℂ) (d : HorizDir F n) :
    horizKakeyaMaximal F_fun d ≤
      FiniteFieldIncidence.kakeyaMaximal (fiberAggNormN u F_fun) (horizDirEquivFin2n d) := by
  classical
  rw [horizKakeyaMaximal_le_iff]
  intro p
  let e := prodFinLinearEquivFin2n F n
  have hd_eq : horizDirEquivFin2n d =
      Projectivization.mk F (e d.rep) (map_zero e ▸ e.injective.ne d.rep_ne_zero) := by
    conv_lhs => rw [← Projectivization.mk_rep d, horizDirEquivFin2n_mk]
  let φ : F → SymplecticHeisenberg F n := fun s ↦ p * ⟨s • d.rep.1, s • d.rep.2, 0⟩
  let ψ : F → (Fin (2 * n) → F) := fun s ↦ e (p.x, p.y) + s • e d.rep
  have hφ_inj : Function.Injective φ := fun s₁ s₂ hs ↦ by
    have hm := mul_left_cancel hs
    by_cases h1 : d.rep.1 ≠ 0
    · exact smul_left_injective F h1 (congrArg SymplecticHeisenberg.x hm)
    · exact smul_left_injective F
        (fun h2 ↦ d.rep_ne_zero (Prod.ext (not_not.mp h1) h2))
        (congrArg SymplecticHeisenberg.y hm)
  have hψ_inj : Function.Injective ψ := fun s₁ s₂ hs ↦ by
    have hsub : (s₁ - s₂) • e d.rep = 0 := by rw [sub_smul, sub_eq_zero]; exact add_left_cancel hs
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (map_zero e ▸ e.injective.ne d.rep_ne_zero))
  have hL_eq : horizLineOfDir p d = Finset.univ.image φ := by ext z; simp [φ, eq_comm]
  have hell_eq : FiniteFieldIncidence.vecAffineLineOfDir (e (p.x, p.y))
      (horizDirEquivFin2n d) = Finset.univ.image ψ := by
    ext w
    rw [hd_eq, FiniteFieldIncidence.vecAffineLineOfDir_mk,
      FiniteFieldIncidence.mem_vecAffineLine_iff, Finset.mem_image]
    simp [ψ, eq_comm]
  have hterm : ∀ s : F, ‖F_fun (φ s)‖ ≤ fiberAggNormN u F_fun (ψ s) := fun s ↦ by
    have hxy : e.symm (ψ s) = ((φ s).x, (φ s).y) := by
      dsimp only [ψ, φ]; rw [← map_smul, ← map_add, e.symm_apply_apply]; ext i <;> rfl
    rw [fiberAggNormN_def, hxy]
    exact norm_apply_le_finiteLpNorm hu (fun t : F ↦ F_fun ⟨(φ s).x, (φ s).y, t⟩) (φ s).t
  calc ∑ z ∈ horizLineOfDir p d, ‖F_fun z‖
      = ∑ s : F, ‖F_fun (φ s)‖ := by rw [hL_eq, Finset.sum_image (fun x _ y _ h ↦ hφ_inj h)]
    _ ≤ ∑ s : F, fiberAggNormN u F_fun (ψ s) := Finset.sum_le_sum fun s _ ↦ hterm s
    _ = ∑ s : F, |fiberAggNormN u F_fun (ψ s)| := Finset.sum_congr rfl fun s _ ↦
        (abs_of_nonneg (fiberAggNormN_nonneg u F_fun (ψ s))).symm
    _ = ∑ w ∈ FiniteFieldIncidence.vecAffineLineOfDir (e (p.x, p.y)) (horizDirEquivFin2n d),
          |fiberAggNormN u F_fun w| := by
        rw [hell_eq, Finset.sum_image (fun x _ y _ h ↦ hψ_inj h)]
    _ ≤ FiniteFieldIncidence.kakeyaMaximal (fiberAggNormN u F_fun) (horizDirEquivFin2n d) :=
        FiniteFieldIncidence.sum_vecAffineLineOfDir_le_kakeyaMaximal _ _ _

end Domination

/-! ### 2. Ellenberg–Oberlin–Tao Instantiation and Higher-Rank Diagonal -/

section Diagonal

/-- Specialization of `FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal` at dimension
`d = 2 * n` (`thm:EOT_lines`). -/
theorem thm_EOT_lines {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u_f} [Field F] [Fintype F]
        [Fintype (Projectivization F (Fin (2 * n) → F))] (f : (Fin (2 * n) → F) → ℝ),
        finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) (FiniteFieldIncidence.kakeyaMaximal f) ≤
          C * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) / (2 * n : ℝ)) *
            finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) f := by
  simpa [Nat.cast_mul, Nat.cast_ofNat] using
    FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal.{u_f} (2 * n) (by omega)

/-- Diagonal exponent `τ_{2n}(u)` in `lem:Hn_diagonal`. -/
noncomputable def horizTau (n : ℕ) (u : ℝ≥0∞) : ℝ :=
  if u ≤ (2 * n : ℝ≥0∞) then ((2 * n : ℝ) - 1) * (u⁻¹).toReal else 1 - (u⁻¹).toReal

theorem horizTau_def (n : ℕ) (u : ℝ≥0∞) :
    horizTau n u =
      if u ≤ (2 * n : ℝ≥0∞) then ((2 * n : ℝ) - 1) * (u⁻¹).toReal else 1 - (u⁻¹).toReal := by
  rw [horizTau]

theorem horizTau_of_le {n : ℕ} {u : ℝ≥0∞} (hu : u ≤ (2 * n : ℝ≥0∞)) :
    horizTau n u = ((2 * n : ℝ) - 1) * (u⁻¹).toReal := by
  rw [horizTau_def, ite_eq_left_iff.mpr fun h ↦ absurd hu h]

theorem horizTau_of_ge {n : ℕ} (hn : 1 ≤ n) {u : ℝ≥0∞} (hu : (2 * n : ℝ≥0∞) ≤ u) :
    horizTau n u = 1 - (u⁻¹).toReal := by
  rw [horizTau_def]; split_ifs with h
  · obtain rfl : u = (2 * n : ℝ≥0∞) := le_antisymm h hu
    have hinv : ((2 * (n : ℝ≥0∞))⁻¹).toReal = (2 * (n : ℝ))⁻¹ := by
      rw [ENNReal.toReal_inv]; norm_cast
    rw [hinv]
    have hne : (2 * (n : ℝ)) ≠ 0 := by positivity
    field_simp
  · rfl

private lemma inv_toReal_nonneg (u : ℝ≥0∞) : 0 ≤ (u⁻¹).toReal := ENNReal.toReal_nonneg

private lemma inv_toReal_le_one {u : ℝ≥0∞} (hu : 1 ≤ u) : (u⁻¹).toReal ≤ 1 := by
  have h1 : u⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hu
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

private lemma inv_toReal_lt_one {u : ℝ≥0∞} (hu : 1 < u) : (u⁻¹).toReal < 1 := by
  have h1 : u⁻¹ < 1 := by simpa using ENNReal.inv_strictAnti hu
  simpa using
    (ENNReal.toReal_lt_toReal (lt_trans h1 ENNReal.one_lt_top).ne ENNReal.one_ne_top).2 h1

private lemma two_mul_natCast_ennreal (n : ℕ) : (2 * (n : ℝ≥0∞)) = ((2 * n : ℕ) : ℝ≥0∞) := by
  push_cast; rfl

private lemma two_mul_sub_one_cast {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n - 1 : ℕ) : ℝ) = (2 * n : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega)]; push_cast; ring

private lemma two_mul_natCast_ge_one {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ≥0∞) ≤ ((2 * n : ℕ) : ℝ≥0∞) := by
  exact_mod_cast (by omega : 1 ≤ 2 * n)

private lemma two_mul_natCast_inv {n : ℕ} (hn : 1 ≤ n) :
    ((2 * n : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 * (n : ℝ))⁻¹ := by
  have hpos : 0 < 2 * (n : ℝ) := by positivity
  rw [← ENNReal.ofReal_natCast]; push_cast; rw [← ENNReal.ofReal_inv_of_pos hpos]

private lemma inv_le_toReal_of_le {n : ℕ} {u : ℝ≥0∞} (hu1 : 1 ≤ u)
    (hu : u ≤ (2 * n : ℝ≥0∞)) : (2 * (n : ℝ))⁻¹ ≤ (u⁻¹).toReal := by
  have hinv : (2 * (n : ℝ≥0∞))⁻¹ ≤ u⁻¹ := ENNReal.inv_strictAnti.antitone hu
  have hto := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu1).ne') hinv
  rw [ENNReal.toReal_inv] at hto; simpa using hto

private lemma toReal_inv_le_of_ge {n : ℕ} (hn : 1 ≤ n) {u : ℝ≥0∞}
    (hu : (2 * n : ℝ≥0∞) ≤ u) : (u⁻¹).toReal ≤ (2 * (n : ℝ))⁻¹ := by
  have h2n_ne0 : (2 * (n : ℝ≥0∞)) ≠ 0 := by
    rw [two_mul_natCast_ennreal]; exact Nat.cast_ne_zero.mpr (by omega)
  have hinv : u⁻¹ ≤ (2 * (n : ℝ≥0∞))⁻¹ := ENNReal.inv_strictAnti.antitone hu
  have hto := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr h2n_ne0) hinv
  rw [ENNReal.toReal_inv] at hto; simpa using hto

private lemma ofReal_toReal_inv {u : ℝ≥0∞} (hu : 1 ≤ u) :
    ENNReal.ofReal (u⁻¹).toReal = u⁻¹ :=
  ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hu).ne')

private lemma interp_one_to_2n_mem {n : ℕ} (hn : 1 ≤ n) {u : ℝ≥0∞} (hu1 : 1 ≤ u)
    (hu2n : u ≤ (2 * n : ℝ≥0∞)) (θ : ℝ)
    (hθ : θ = (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal)) :
    0 ≤ θ ∧ θ ≤ 1 ∧
      u⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * ((2 * n : ℕ) : ℝ≥0∞)⁻¹ := by
  have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  subst hθ
  have hθ0 : 0 ≤ (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal) :=
    mul_nonneg (div_nonneg h2n_pos.le h2n1_pos.le) (sub_nonneg.mpr (inv_toReal_le_one hu1))
  have hθ1 : (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal) ≤ 1 := by
    calc (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal)
        ≤ (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (2 * (n : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left (inv_le_toReal_of_le hu1 hu2n) 1)
            (div_nonneg h2n_pos.le h2n1_pos.le)
      _ = 1 := by field_simp
  refine ⟨hθ0, hθ1, ?_⟩
  have hr : 1 - (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal) +
      (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal) * (2 * (n : ℝ))⁻¹ =
      (u⁻¹).toReal := by field_simp; ring
  rw [inv_one, mul_one, two_mul_natCast_inv hn, ← ENNReal.ofReal_mul hθ0,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) (mul_nonneg hθ0 (by positivity)), hr,
    ofReal_toReal_inv hu1]

/-- Linearized averaging operator `(horizLineOpN p g) d = ∑ z ∈ horizLineOfDir (p d) d, g z`
associated to a selection `p : HorizDir F n → SymplecticHeisenberg F n`. -/
noncomputable def horizLineOpN {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : HorizDir F n → SymplecticHeisenberg F n) :
    (SymplecticHeisenberg F n → ℂ) →ₗ[ℂ] (HorizDir F n → ℂ) where
  toFun g d := ∑ z ∈ horizLineOfDir (p d) d, g z
  map_add' g₁ g₂ := by ext d; simp [Finset.sum_add_distrib]
  map_smul' c g := by ext d; simp [Finset.mul_sum]

@[simp] theorem horizLineOpN_apply {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : HorizDir F n → SymplecticHeisenberg F n) (g : SymplecticHeisenberg F n → ℂ)
    (d : HorizDir F n) : horizLineOpN p g d = ∑ z ∈ horizLineOfDir (p d) d, g z := by
  rw [horizLineOpN]; rfl

theorem norm_horizLineOpN_apply_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : HorizDir F n → SymplecticHeisenberg F n) (g : SymplecticHeisenberg F n → ℂ)
    (d : HorizDir F n) : ‖horizLineOpN p g d‖ ≤ horizKakeyaMaximal g d := by
  rw [horizLineOpN_apply]
  exact (norm_sum_le _ _).trans (sum_horizLineOfDir_le_horizKakeyaMaximal g (p d) d)

theorem horizLineOpN_l1_to_r {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : HorizDir F n → SymplecticHeisenberg F n) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (g : SymplecticHeisenberg F n → ℂ) :
    finiteLpNorm r (horizLineOpN p g) ≤
      (Fintype.card (HorizDir F n) : ℝ) ^ (r⁻¹).toReal * finiteLpNorm 1 g := by
  have hpt : ∀ d : HorizDir F n, ‖horizLineOpN p g d‖ ≤ finiteLpNorm 1 g := fun d ↦
    (norm_horizLineOpN_apply_le p g d).trans
      ((horizKakeyaMaximal_le_sum g d).trans_eq (finiteLpNorm_one g).symm)
  have hinf : finiteLpNorm ∞ (horizLineOpN p g) ≤ finiteLpNorm 1 g :=
    (finiteLpNorm_top_le_iff (finiteLpNorm_nonneg 1 g) _).mpr hpt
  have hemb := finiteLpNorm_le_card_rpow_mul hr le_top (horizLineOpN p g)
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero] at hemb
  exact hemb.trans (mul_le_mul_of_nonneg_left hinf (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma kakeyaMaximal_all_u {F : Type u_f} [Field F] [Fintype F] {n : ℕ}
    [Fintype (Projectivization F (Fin (2 * n) → F))] (hn : 1 ≤ n)
    {C2n : ℝ} (hC2n : 0 < C2n)
    (hEOT : ∀ (f : (Fin (2 * n) → F) → ℝ),
      finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) (FiniteFieldIncidence.kakeyaMaximal f) ≤
        C2n * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) / (2 * n : ℝ)) *
          finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) f)
    {u : ℝ≥0∞} (hu : 1 ≤ u) (G : (Fin (2 * n) → F) → ℝ) (hG : ∀ z, 0 ≤ G z) :
    finiteLpNorm u (FiniteFieldIncidence.kakeyaMaximal G) ≤
      (if u ≤ (2 * n : ℝ≥0∞) then
        2 ^ (1 - (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal)) *
          C2n ^ ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal))
      else C2n ^ ((2 * (n : ℝ)) * (u⁻¹).toReal)) *
        (Fintype.card F : ℝ) ^ horizTau n u * finiteLpNorm u G := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let p_aff : Projectivization F (Fin (2 * n) → F) → (Fin (2 * n) → F) := fun ω ↦
    Classical.choose (FiniteFieldIncidence.exists_vecAffineLineOfDir_eq_kakeyaMaximal G ω)
  have hp_aff : ∀ ω, FiniteFieldIncidence.kakeyaMaximal G ω =
      ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, |G z| := fun ω ↦
    Classical.choose_spec (FiniteFieldIncidence.exists_vecAffineLineOfDir_eq_kakeyaMaximal G ω)
  let T : ((Fin (2 * n) → F) → ℂ) →ₗ[ℂ] (Projectivization F (Fin (2 * n) → F) → ℂ) :=
    { toFun := fun g ω ↦ ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, g z
      map_add' := fun g₁ g₂ ↦ by ext ω; simp [Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by ext ω; simp [Finset.mul_sum] }
  let GC : (Fin (2 * n) → F) → ℂ := fun z ↦ (G z : ℂ)
  have hGC_norm : finiteLpNorm u GC = finiteLpNorm u G := by
    rw [← finiteLpNorm_norm, ← finiteLpNorm_norm (f := G)]
    congr 1; ext z; simp [GC, abs_of_nonneg (hG z)]
  have hMG_eq :
      finiteLpNorm u (FiniteFieldIncidence.kakeyaMaximal G) = finiteLpNorm u (T GC) := by
    rw [← finiteLpNorm_norm (f := T GC),
      ← finiteLpNorm_norm (f := FiniteFieldIncidence.kakeyaMaximal G)]
    congr 1; ext ω
    have hsum : (∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, (G z : ℂ)) =
        ((∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, |G z| : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun z _ ↦ by rw [abs_of_nonneg (hG z)]
    have hTω : ‖T GC ω‖ = FiniteFieldIncidence.kakeyaMaximal G ω := by
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, GC]
      rw [hsum, Complex.norm_real, ← hp_aff ω,
        Real.norm_of_nonneg (FiniteFieldIncidence.kakeyaMaximal_nonneg G ω)]
    rw [hTω, Real.norm_of_nonneg (FiniteFieldIncidence.kakeyaMaximal_nonneg G ω)]
  have hT_l2n : ∀ g, finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) (T g) ≤
      (C2n * q ^ (((2 * n : ℝ) - 1) / (2 * n : ℝ))) *
        finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) g := fun g ↦ by
    have hpt : ∀ ω, ‖T g ω‖ ≤ FiniteFieldIncidence.kakeyaMaximal (fun z ↦ ‖g z‖) ω := fun ω ↦ by
      dsimp only [T]; refine (norm_sum_le _ _).trans ?_
      have hcongr : ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, ‖g z‖ =
          ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, |‖g z‖| :=
        Finset.sum_congr rfl fun z _ ↦ (abs_of_nonneg (norm_nonneg _)).symm
      rw [hcongr]; exact FiniteFieldIncidence.sum_vecAffineLineOfDir_le_kakeyaMaximal _ _ _
    have hm : finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) (T g) ≤
        finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞)
          (FiniteFieldIncidence.kakeyaMaximal (fun z ↦ ‖g z‖)) :=
      finiteLpNorm_mono_of_le fun ω ↦ by
        rw [Real.norm_of_nonneg (FiniteFieldIncidence.kakeyaMaximal_nonneg _ ω)]; exact hpt ω
    exact hm.trans ((hEOT _).trans_eq (by rw [finiteLpNorm_norm]))
  have h2n_ge1 := two_mul_natCast_ge_one hn
  have h2n_pos : 0 < 2 * (n : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  have h2n_pos' : 0 < 2 * (n : ℝ) := by positivity
  by_cases hu_le : u ≤ (2 * n : ℝ≥0∞)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_le h, horizTau_of_le hu_le, hMG_eq, ← hGC_norm]
    let θ : ℝ := (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal)
    obtain ⟨hθ0, hθ1, hu_eq⟩ := interp_one_to_2n_mem hn hu hu_le θ rfl
    have hcard_p : Fintype.card (Projectivization F (Fin (2 * n) → F)) ≤
        2 * Fintype.card F ^ (2 * n - 1) := by
      rw [← Fintype.card_congr (horizDirEquivFin2n (F := F) (n := n))]
      exact card_horizDir_le hn
    have hT_l1 : ∀ g, finiteLpNorm 1 (T g) ≤
        (2 * q ^ ((2 * n : ℝ) - 1)) * finiteLpNorm 1 g := fun g ↦ by
      rw [finiteLpNorm_one]
      calc ∑ ω : Projectivization F (Fin (2 * n) → F), ‖T g ω‖
          ≤ ∑ _ω : Projectivization F (Fin (2 * n) → F), finiteLpNorm 1 g :=
            Finset.sum_le_sum fun ω _ ↦ (norm_sum_le _ _).trans
              ((Finset.sum_le_univ_sum_of_nonneg fun z ↦ norm_nonneg (g z)).trans_eq
                (finiteLpNorm_one g).symm)
        _ = (Fintype.card (Projectivization F (Fin (2 * n) → F)) : ℝ) * finiteLpNorm 1 g := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (2 * q ^ ((2 * n : ℝ) - 1)) * finiteLpNorm 1 g := by
            refine mul_le_mul_of_nonneg_right ?_ (finiteLpNorm_nonneg 1 g)
            have hcast : (Fintype.card (Projectivization F (Fin (2 * n) → F)) : ℝ) ≤
                2 * q ^ ((2 * n - 1 : ℕ) : ℝ) := by
              simpa [q, Real.rpow_natCast] using (Nat.cast_le (α := ℝ)).mpr hcard_p
            rwa [two_mul_sub_one_cast hn] at hcast
    have hinterp := finiteLpNorm_rieszThorin le_rfl h2n_ge1 ⟨hθ0, hθ1⟩ hu_eq hu_eq
      (by positivity) (by positivity) hT_l1 hT_l2n GC
    refine hinterp.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hq_pos.le _),
      Real.mul_rpow hC2n.le (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hq_pos.le, ← Real.rpow_mul hq_pos.le]
    have hexp : ((2 * (n : ℝ)) - 1) * (1 - θ) + ((2 * (n : ℝ)) - 1) / (2 * (n : ℝ)) * θ =
        ((2 * (n : ℝ)) - 1) * (u⁻¹).toReal := by dsimp only [θ]; field_simp; ring
    calc 2 ^ (1 - θ) * q ^ (((2 * (n : ℝ)) - 1) * (1 - θ)) *
          (C2n ^ θ * q ^ (((2 * (n : ℝ)) - 1) / (2 * (n : ℝ)) * θ)) * finiteLpNorm u GC
        = (2 ^ (1 - θ) * C2n ^ θ) *
            (q ^ (((2 * (n : ℝ)) - 1) * (1 - θ)) *
              q ^ (((2 * (n : ℝ)) - 1) / (2 * (n : ℝ)) * θ)) * finiteLpNorm u GC := by ring
      _ = (2 ^ (1 - θ) * C2n ^ θ) * q ^ (((2 * (n : ℝ)) - 1) * (u⁻¹).toReal) *
            finiteLpNorm u GC := by rw [← Real.rpow_add hq_pos, hexp]
  · have hu_ge : (2 * n : ℝ≥0∞) ≤ u := le_of_not_ge hu_le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_le, horizTau_of_ge hn hu_ge, hMG_eq, ← hGC_norm]
    let θ : ℝ := 1 - (2 * (n : ℝ)) * (u⁻¹).toReal
    have hθ0 : 0 ≤ θ := by
      have : (2 * (n : ℝ)) * (u⁻¹).toReal ≤ 1 :=
        (mul_le_mul_of_nonneg_left (toReal_inv_le_of_ge hn hu_ge) h2n_pos'.le).trans_eq
          (mul_inv_cancel₀ h2n_pos'.ne')
      dsimp only [θ]; linarith
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]; linarith [mul_nonneg h2n_pos'.le (inv_toReal_nonneg u)]
    have hu_eq : u⁻¹ = ENNReal.ofReal (1 - θ) * ((2 * n : ℕ) : ℝ≥0∞)⁻¹ +
        ENNReal.ofReal θ * ∞⁻¹ := by
      have hr : (1 - θ) * (2 * (n : ℝ))⁻¹ = (u⁻¹).toReal := by dsimp only [θ]; field_simp; ring
      rw [ENNReal.inv_top, mul_zero, add_zero, two_mul_natCast_inv hn,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ1), hr, ofReal_toReal_inv hu]
    have hT_linf : ∀ g, finiteLpNorm ∞ (T g) ≤ q * finiteLpNorm ∞ g := fun g ↦ by
      refine (finiteLpNorm_top_le_iff (mul_nonneg hq_pos.le (finiteLpNorm_nonneg ∞ g)) _).mpr ?_
      intro ω; dsimp only [T]
      calc ‖∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, g z‖
          ≤ ∑ z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, ‖g z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _z ∈ FiniteFieldIncidence.vecAffineLineOfDir (p_aff ω) ω, finiteLpNorm ∞ g :=
            Finset.sum_le_sum fun z _ ↦ norm_apply_le_finiteLpNorm_top g z
        _ = q * finiteLpNorm ∞ g := by
            rw [Finset.sum_const, FiniteFieldIncidence.card_vecAffineLineOfDir, nsmul_eq_mul]
    have hinterp := finiteLpNorm_rieszThorin h2n_ge1 le_top ⟨hθ0, hθ1⟩ hu_eq hu_eq
      (by positivity) hq_pos.le hT_l2n hT_linf GC
    refine hinterp.trans_eq ?_
    have h1θ : 1 - θ = (2 * (n : ℝ)) * (u⁻¹).toReal := by dsimp only [θ]; ring
    have hexp : ((2 * (n : ℝ)) - 1) / (2 * (n : ℝ)) * (1 - θ) + θ = 1 - (u⁻¹).toReal := by
      dsimp only [θ]; field_simp; ring
    rw [Real.mul_rpow hC2n.le (Real.rpow_nonneg hq_pos.le _), ← Real.rpow_mul hq_pos.le]
    calc C2n ^ (1 - θ) * q ^ (((2 * (n : ℝ)) - 1) / (2 * (n : ℝ)) * (1 - θ)) * q ^ θ *
          finiteLpNorm u GC
        = C2n ^ (1 - θ) * (q ^ (((2 * (n : ℝ)) - 1) / (2 * (n : ℝ)) * (1 - θ)) * q ^ θ) *
            finiteLpNorm u GC := by ring
      _ = C2n ^ ((2 * (n : ℝ)) * (u⁻¹).toReal) * q ^ (1 - (u⁻¹).toReal) *
            finiteLpNorm u GC := by rw [← Real.rpow_add hq_pos, hexp, h1θ]

/-- Higher-rank diagonal estimate (`lem:Hn_diagonal`): for `1 ≤ n` and `1 ≤ u ≤ ∞`,
`‖M_{H_n} F‖_{ℓ^u(ℙ^{2n-1})} ≤ C_{n,u} q^{τ_{2n}(u)} ‖F‖_{ℓ^u(H_n)}` with `C_{n,u}` independent
of the finite field `F`. -/
theorem lem_Hn_diagonal {n : ℕ} (hn : 1 ≤ n) {u : ℝ≥0∞} (hu : 1 ≤ u) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u_f) [Field F] [Fintype F] (F_fun : SymplecticHeisenberg F n → ℂ),
        finiteLpNorm u (horizKakeyaMaximal F_fun) ≤
          C * (Fintype.card F : ℝ) ^ horizTau n u * finiteLpNorm u F_fun := by
  obtain ⟨C2n, hC2n, hEOT⟩ := thm_EOT_lines.{u_f} hn
  let C : ℝ := if u ≤ (2 * n : ℝ≥0∞) then
    2 ^ (1 - (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal)) *
      C2n ^ ((2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal))
  else C2n ^ ((2 * (n : ℝ)) * (u⁻¹).toReal)
  have hC : 0 < C := by dsimp only [C]; split_ifs <;> positivity
  refine ⟨C, hC, fun F _ _ F_fun ↦ ?_⟩
  let _ : Fintype (Projectivization F (Fin (2 * n) → F)) := Fintype.ofFinite _
  have hdom : finiteLpNorm u (horizKakeyaMaximal F_fun) ≤
      finiteLpNorm u (FiniteFieldIncidence.kakeyaMaximal (fiberAggNormN u F_fun)) := by
    have hcomp : finiteLpNorm u (fun d : HorizDir F n ↦
        FiniteFieldIncidence.kakeyaMaximal (fiberAggNormN u F_fun) (horizDirEquivFin2n d)) =
        finiteLpNorm u (FiniteFieldIncidence.kakeyaMaximal (fiberAggNormN u F_fun)) :=
      finiteLpNorm_comp_equiv horizDirEquivFin2n hu _
    rw [← hcomp]
    refine finiteLpNorm_mono_of_le fun d ↦ ?_
    rw [Real.norm_of_nonneg (horizKakeyaMaximal_nonneg F_fun d),
      Real.norm_of_nonneg (FiniteFieldIncidence.kakeyaMaximal_nonneg _ _)]
    exact lem_Hn_domination hu F_fun d
  have hall := kakeyaMaximal_all_u hn hC2n (fun f ↦ hEOT f) hu (fiberAggNormN u F_fun)
    (fiberAggNormN_nonneg u F_fun)
  rw [finiteLpNorm_fiberAggNormN hu F_fun] at hall
  exact hdom.trans hall

/-- Uniform-over-line-families bound for `horizLineOpN` at `(2 * n, 2 * n)`. -/
theorem horizLineOpN_l2n_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type u_f) [Field F] [Fintype F]
        (p : HorizDir F n → SymplecticHeisenberg F n) (g : SymplecticHeisenberg F n → ℂ),
        finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) (horizLineOpN p g) ≤
          C * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) / (2 * n : ℝ)) *
            finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) g := by
  obtain ⟨C, hC, hdiag⟩ := lem_Hn_diagonal.{u_f} hn (two_mul_natCast_ge_one hn)
  refine ⟨C, hC, fun F _ _ p g ↦ ?_⟩
  have hm : finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) (horizLineOpN p g) ≤
      finiteLpNorm ((2 * n : ℕ) : ℝ≥0∞) (horizKakeyaMaximal g) :=
    finiteLpNorm_mono_of_le fun d ↦ by
      rw [Real.norm_of_nonneg (horizKakeyaMaximal_nonneg g d)]
      exact norm_horizLineOpN_apply_le p g d
  have htau : horizTau n ((2 * n : ℕ) : ℝ≥0∞) = ((2 * n : ℝ) - 1) / (2 * n : ℝ) := by
    rw [horizTau_of_le (by rw [two_mul_natCast_ennreal]), ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv]
    push_cast; rfl
  exact hm.trans (htau ▸ hdiag F g)

end Diagonal

/-! ### 3. Mixed-Norm Upper Bounds (`lem:Hn_upper_1`–`lem:Hn_upper_5`) -/

section UpperBounds

private lemma card_horizDir_rpow_le {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 ≤ α) :
    (Fintype.card (HorizDir F n) : ℝ) ^ α ≤
      2 ^ α * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * α) := by
  have hle : (Fintype.card (HorizDir F n) : ℝ) ≤
      2 * (Fintype.card F : ℝ) ^ ((2 * n : ℝ) - 1) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (card_horizDir_le (F := F) hn)
    push_cast at h; rwa [← Real.rpow_natCast, two_mul_sub_one_cast hn] at h
  calc (Fintype.card (HorizDir F n) : ℝ) ^ α
      ≤ (2 * (Fintype.card F : ℝ) ^ ((2 * n : ℝ) - 1)) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle hα
    _ = 2 ^ α * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * α) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _)]

private lemma horizKakeyaMaximal_lin_eq {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {u v : ℝ≥0∞} (F_fun : SymplecticHeisenberg F n → ℂ) :
    ∃ p : HorizDir F n → SymplecticHeisenberg F n,
      finiteLpNorm v (horizKakeyaMaximal F_fun) =
        finiteLpNorm v (horizLineOpN p (fun z ↦ (‖F_fun z‖ : ℂ))) ∧
      finiteLpNorm u (fun z ↦ (‖F_fun z‖ : ℂ)) = finiteLpNorm u F_fun := by
  classical
  let p : HorizDir F n → SymplecticHeisenberg F n := fun d ↦
    Classical.choose (exists_eq_horizKakeyaMaximal F_fun d)
  have hp : ∀ d, horizKakeyaMaximal F_fun d = ∑ z ∈ horizLineOfDir (p d) d, ‖F_fun z‖ :=
    fun d ↦ Classical.choose_spec (exists_eq_horizKakeyaMaximal F_fun d)
  refine ⟨p, ?_, ?_⟩
  · rw [← finiteLpNorm_norm (f := horizKakeyaMaximal F_fun),
      ← finiteLpNorm_norm (f := horizLineOpN p (fun z ↦ (‖F_fun z‖ : ℂ)))]
    congr 1; ext d
    rw [horizLineOpN_apply,
      show (∑ z ∈ horizLineOfDir (p d) d, (‖F_fun z‖ : ℂ)) =
        ((∑ z ∈ horizLineOfDir (p d) d, ‖F_fun z‖ : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      ← hp d, Real.norm_of_nonneg (horizKakeyaMaximal_nonneg F_fun d)]
  · rw [← finiteLpNorm_norm (f := fun z ↦ (‖F_fun z‖ : ℂ)), ← finiteLpNorm_norm (f := F_fun)]
    congr 1; ext z; simp

/-- `lem:Hn_upper_1`: `1 ≤ v ≤ u ≤ 2 * n → A_n(u, v) ≤ (2n - 1) / v`. -/
theorem lem_Hn_upper_1 {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hv : 1 ≤ v) (hvu : v ≤ u)
    (hu : u ≤ (2 * n : ℝ≥0∞)) :
    horizKakeyaExp.{u_f} n u v ≤ ((2 * n : ℝ) - 1) * (v⁻¹).toReal := by
  have hu1 : 1 ≤ u := hv.trans hvu
  obtain ⟨C, hC, hdiag⟩ := lem_Hn_diagonal.{u_f} hn hu1
  have hv_top : v⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hv).ne'
  have hdiff_nn : 0 ≤ (v⁻¹).toReal - (u⁻¹).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hv_top (ENNReal.inv_strictAnti.antitone hvu))
  have h2n1_nn : 0 ≤ (2 * (n : ℝ)) - 1 := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  refine horizKakeyaExp_le_of_estimate (mul_nonneg h2n1_nn (inv_toReal_nonneg v))
    (by positivity : 0 < 2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) * C) fun F _ _ F_fun ↦ ?_
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hstep := mul_le_mul (card_horizDir_rpow_le (F := F) hn hdiff_nn)
    (horizTau_of_le hu ▸ hdiag F F_fun) (finiteLpNorm_nonneg u _) (by positivity)
  refine (finiteLpNorm_le_card_rpow_mul hv hvu (horizKakeyaMaximal F_fun)).trans
    (hstep.trans_eq ?_)
  rw [show ((2 * n : ℝ) - 1) * (v⁻¹).toReal =
      ((2 * n : ℝ) - 1) * ((v⁻¹).toReal - (u⁻¹).toReal) + ((2 * n : ℝ) - 1) * (u⁻¹).toReal by
    ring, Real.rpow_add hq_pos]
  ring

/-- Endpoint `u = 1` case of the `(2n - 1) / v` upper bound (`1 ≤ v ≤ ∞`). -/
theorem lem_Hn_upper_1_one {n : ℕ} (hn : 1 ≤ n) {v : ℝ≥0∞} (hv : 1 ≤ v) :
    horizKakeyaExp.{u_f} n 1 v ≤ ((2 * n : ℝ) - 1) * (v⁻¹).toReal := by
  have h2n1_nn : 0 ≤ (2 * (n : ℝ)) - 1 := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  refine horizKakeyaExp_le_of_estimate (mul_nonneg h2n1_nn (inv_toReal_nonneg v))
    (by positivity : 0 < (2 : ℝ) ^ (v⁻¹).toReal) fun F _ _ F_fun ↦ ?_
  have hemb := finiteLpNorm_le_card_rpow_mul hv le_top (horizKakeyaMaximal F_fun)
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero] at hemb
  have hinf : finiteLpNorm ∞ (horizKakeyaMaximal F_fun) ≤ finiteLpNorm 1 F_fun :=
    (finiteLpNorm_top_le_iff (finiteLpNorm_nonneg 1 F_fun) _).mpr fun d ↦ by
      rw [Real.norm_of_nonneg (horizKakeyaMaximal_nonneg F_fun d)]
      exact (horizKakeyaMaximal_le_sum F_fun d).trans_eq (finiteLpNorm_one F_fun).symm
  have hstep := mul_le_mul (card_horizDir_rpow_le (F := F) hn (inv_toReal_nonneg v)) hinf
    (finiteLpNorm_nonneg _ _) (by positivity)
  exact hemb.trans (hstep.trans_eq (by ring))

/-- `lem:Hn_upper_4`:
`1 < u < 2n`, `u ≤ v`, and `(2n - 1)⁻¹ (1 - 1/u) ≤ 1/v → A_n(u, v) ≤ (2n - 1) / v`. -/
theorem lem_Hn_upper_4 {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu1 : 1 < u)
    (hu2n : u < (2 * n : ℝ≥0∞)) (huv : u ≤ v)
    (hslope : (((2 * n : ℝ) - 1)⁻¹) * (1 - (u⁻¹).toReal) ≤ (v⁻¹).toReal) :
    horizKakeyaExp.{u_f} n u v ≤ ((2 * n : ℝ) - 1) * (v⁻¹).toReal := by
  obtain ⟨C2n, hC2n, h2n_bound⟩ := horizLineOpN_l2n_bound.{u_f} hn
  have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  let θ : ℝ := (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal)
  obtain ⟨hθ0, _, hu_eq⟩ := interp_one_to_2n_mem hn hu1.le hu2n.le θ rfl
  have hinv_gt : (2 * (n : ℝ))⁻¹ < (u⁻¹).toReal := by
    have hlt := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr (by
      rw [two_mul_natCast_ennreal]; exact Nat.cast_ne_zero.mpr (by omega)))
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hu1).ne')).2 (ENNReal.inv_strictAnti hu2n)
    rwa [ENNReal.toReal_inv, show (2 * (n : ℝ≥0∞)).toReal = 2 * (n : ℝ) by norm_cast] at hlt
  have hθ1 : θ < 1 := by
    calc θ < (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (2 * (n : ℝ))⁻¹) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_left hinv_gt 1) (div_pos h2n_pos h2n1_pos)
      _ = 1 := by field_simp
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  let inv_r : ℝ := ((v⁻¹).toReal - θ / (2 * (n : ℝ))) / (1 - θ)
  have hθ_div : θ / (2 * (n : ℝ)) = ((2 * (n : ℝ)) - 1)⁻¹ * (1 - (u⁻¹).toReal) := by
    dsimp only [θ]; field_simp
  have hinv_r_nn : 0 ≤ inv_r := div_nonneg (sub_nonneg.mpr (hθ_div ▸ hslope)) h1θ_pos.le
  have hv1 : 1 ≤ v := hu1.le.trans huv
  have hinv_vu : (v⁻¹).toReal ≤ (u⁻¹).toReal :=
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hu1).ne')
      (ENNReal.inv_strictAnti.antitone huv)
  have hinv_r_le1 : inv_r ≤ 1 := by
    rw [div_le_one h1θ_pos, sub_le_iff_le_add']
    have hid : 1 - θ + θ / (2 * (n : ℝ)) = (u⁻¹).toReal := by dsimp only [θ]; field_simp; ring
    linarith [hinv_vu, hid]
  let r : ℝ≥0∞ := (ENNReal.ofReal inv_r)⁻¹
  have hr1 : 1 ≤ r := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hinv_r_le1)
  have hr_inv : (r⁻¹).toReal = inv_r := by
    dsimp only [r]; rw [inv_inv, ENNReal.toReal_ofReal hinv_r_nn]
  have hv_eq : v⁻¹ = ENNReal.ofReal (1 - θ) * r⁻¹ +
      ENNReal.ofReal θ * ((2 * n : ℕ) : ℝ≥0∞)⁻¹ := by
    have hr_alg : (1 - θ) * inv_r + θ * (2 * (n : ℝ))⁻¹ = (v⁻¹).toReal := by
      dsimp only [inv_r]; field_simp; ring
    rw [show r⁻¹ = ENNReal.ofReal inv_r by dsimp only [r]; rw [inv_inv],
      two_mul_natCast_inv hn, ← ENNReal.ofReal_mul h1θ_pos.le, ← ENNReal.ofReal_mul hθ0,
      ← ENNReal.ofReal_add (mul_nonneg h1θ_pos.le hinv_r_nn) (mul_nonneg hθ0 (by positivity)),
      hr_alg, ofReal_toReal_inv hv1]
  let C_uv : ℝ := 2 ^ (inv_r * (1 - θ)) * C2n ^ θ
  refine horizKakeyaExp_le_of_estimate (mul_nonneg h2n1_pos.le (inv_toReal_nonneg v))
    (by positivity : 0 < C_uv) fun F _ _ F_fun ↦ ?_
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨p, hp_v, hp_u⟩ := horizKakeyaMaximal_lin_eq (u := u) (v := v) F_fun
  have hT_r : ∀ g, finiteLpNorm r (horizLineOpN p g) ≤
      (2 ^ inv_r * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * inv_r)) * finiteLpNorm 1 g :=
    fun g ↦ (horizLineOpN_l1_to_r p hr1 g).trans (mul_le_mul_of_nonneg_right
      (hr_inv ▸ card_horizDir_rpow_le (F := F) hn (hr_inv ▸ hinv_r_nn))
      (finiteLpNorm_nonneg 1 g))
  have hinterp := finiteLpNorm_rieszThorin hr1 (two_mul_natCast_ge_one hn) ⟨hθ0, hθ1.le⟩ hu_eq
    hv_eq (by positivity) (by positivity) hT_r (fun g ↦ h2n_bound F p g)
    (fun z ↦ (‖F_fun z‖ : ℂ))
  rw [hp_v, ← hp_u]
  refine hinterp.trans_eq ?_
  have hexp : ((2 * (n : ℝ)) - 1) * inv_r * (1 - θ) +
      ((2 * (n : ℝ)) - 1) / (2 * (n : ℝ)) * θ = ((2 * (n : ℝ)) - 1) * (v⁻¹).toReal := by
    dsimp only [inv_r]; field_simp; ring
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC2n.le (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _)]
  calc 2 ^ (inv_r * (1 - θ)) * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * inv_r * (1 - θ)) *
        (C2n ^ θ * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) / (2 * (n : ℝ)) * θ)) *
        finiteLpNorm u (fun z ↦ (‖F_fun z‖ : ℂ))
      = C_uv * ((Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * inv_r * (1 - θ)) *
          (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) / (2 * (n : ℝ)) * θ)) *
          finiteLpNorm u (fun z ↦ (‖F_fun z‖ : ℂ)) := by dsimp only [C_uv]; ring
    _ = C_uv * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * (v⁻¹).toReal) *
          finiteLpNorm u (fun z ↦ (‖F_fun z‖ : ℂ)) := by rw [← Real.rpow_add hq_pos, hexp]

/-- `lem:Hn_upper_2`: `2 * n ≤ u ≤ v ≤ ∞ → A_n(u, v) ≤ 1 - 1 / u`. -/
theorem lem_Hn_upper_2 {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞}
    (hu : (2 * n : ℝ≥0∞) ≤ u) (huv : u ≤ v) :
    horizKakeyaExp.{u_f} n u v ≤ 1 - (u⁻¹).toReal := by
  have hu1 : 1 ≤ u :=
    le_trans (by rw [two_mul_natCast_ennreal]; exact two_mul_natCast_ge_one hn) hu
  obtain ⟨C, hC, hdiag⟩ := lem_Hn_diagonal.{u_f} hn hu1
  refine horizKakeyaExp_le_of_estimate (sub_nonneg.mpr (inv_toReal_le_one hu1)) hC
    fun F _ _ F_fun ↦ ?_
  exact (finiteLpNorm_le_of_le hu1 huv (horizKakeyaMaximal F_fun)).trans
    (horizTau_of_ge hn hu ▸ hdiag F F_fun)

/-- `lem:Hn_upper_5`:
`1 ≤ u ≤ 2 * n`, `1 ≤ v`, `(2n - 1) / v ≤ 1 - 1 / u → A_n(u, v) ≤ 1 - 1 / u`. -/
theorem lem_Hn_upper_5 {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu1 : 1 ≤ u)
    (hu2n : u ≤ (2 * n : ℝ≥0∞)) (hv1 : 1 ≤ v)
    (hslope : ((2 * n : ℝ) - 1) * (v⁻¹).toReal ≤ 1 - (u⁻¹).toReal) :
    horizKakeyaExp.{u_f} n u v ≤ 1 - (u⁻¹).toReal := by
  have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
  have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  rcases eq_or_lt_of_le hu1 with rfl | _
  · simp only [inv_one, ENNReal.toReal_one, sub_self] at hslope ⊢
    have hv_inv0 : (v⁻¹).toReal = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hslope h2n1_pos) (inv_toReal_nonneg v)
    simpa [hv_inv0] using lem_Hn_upper_1_one.{u_f} hn hv1
  · obtain ⟨C2n, hC2n, h2n_bound⟩ := horizLineOpN_l2n_bound.{u_f} hn
    let θ : ℝ := (2 * (n : ℝ)) / (2 * (n : ℝ) - 1) * (1 - (u⁻¹).toReal)
    obtain ⟨hθ0, hθ_le1, hu_eq⟩ := interp_one_to_2n_mem hn hu1 hu2n θ rfl
    let inv_r : ℝ := θ / (2 * (n : ℝ))
    have hinv_r_eq : inv_r = (1 - (u⁻¹).toReal) / (2 * (n : ℝ) - 1) := by
      dsimp only [inv_r, θ]; field_simp
    have hinv_r_le1 : inv_r ≤ 1 := (div_le_one h2n_pos).mpr (hθ_le1.trans (by linarith))
    let r : ℝ≥0∞ := (ENNReal.ofReal inv_r)⁻¹
    have hr1 : 1 ≤ r := ENNReal.one_le_inv.mpr (ENNReal.ofReal_le_one.mpr hinv_r_le1)
    have hrv : r ≤ v := by
      have hv_inv_le : (v⁻¹).toReal ≤ inv_r := by rw [hinv_r_eq, le_div_iff₀ h2n1_pos]; linarith
      exact ENNReal.inv_le_inv.mp <| by
        rw [← ofReal_toReal_inv hv1, show r⁻¹ = ENNReal.ofReal inv_r by dsimp [r]; rw [inv_inv]]
        exact ENNReal.ofReal_le_ofReal hv_inv_le
    have hr_eq : r⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ +
        ENNReal.ofReal θ * ((2 * n : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.inv_top, mul_zero, zero_add, two_mul_natCast_inv hn, ← ENNReal.ofReal_mul hθ0,
        show θ * (2 * (n : ℝ))⁻¹ = inv_r by dsimp only [inv_r]; rw [div_eq_mul_inv],
        show r⁻¹ = ENNReal.ofReal inv_r by dsimp only [r]; rw [inv_inv]]
    refine horizKakeyaExp_le_of_estimate (sub_nonneg.mpr (inv_toReal_le_one hu1))
      (by positivity : 0 < C2n ^ θ) fun F _ _ F_fun ↦ ?_
    obtain ⟨p, hp_v, hp_u⟩ := horizKakeyaMaximal_lin_eq (u := u) (v := v) F_fun
    have hT_inf : ∀ g, finiteLpNorm ∞ (horizLineOpN p g) ≤ 1 * finiteLpNorm 1 g := fun g ↦ by
      simpa using horizLineOpN_l1_to_r p le_top g
    have hinterp := finiteLpNorm_rieszThorin le_top (two_mul_natCast_ge_one hn) ⟨hθ0, hθ_le1⟩
      hu_eq hr_eq zero_le_one (by positivity) hT_inf (fun g ↦ h2n_bound F p g)
      (fun z ↦ (‖F_fun z‖ : ℂ))
    have hmono := finiteLpNorm_le_of_le hr1 hrv (horizLineOpN p (fun z ↦ (‖F_fun z‖ : ℂ)))
    rw [hp_v, ← hp_u]
    refine hmono.trans (hinterp.trans_eq ?_)
    have hexp : ((2 * (n : ℝ)) - 1) / (2 * (n : ℝ)) * θ = 1 - (u⁻¹).toReal := by
      dsimp only [θ]; field_simp
    rw [Real.one_rpow, one_mul, Real.mul_rpow hC2n.le (by positivity),
      ← Real.rpow_mul (Nat.cast_nonneg _), hexp]

/-- `lem:Hn_upper_3`: `2 * n ≤ u ≤ ∞`, `1 ≤ v ≤ u → A_n(u, v) ≤ 1 + (2n - 1) / v - 2n / u`. -/
theorem lem_Hn_upper_3 {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞}
    (hu : (2 * n : ℝ≥0∞) ≤ u) (hv1 : 1 ≤ v) (hvu : v ≤ u) :
    horizKakeyaExp.{u_f} n u v ≤
      1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal - (2 * n : ℝ) * (u⁻¹).toReal := by
  have hu1 : 1 ≤ u := hv1.trans hvu
  obtain ⟨C, hC, hdiag⟩ := lem_Hn_diagonal.{u_f} hn hu1
  have hv_top : v⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hv1).ne'
  have hdiff_nn : 0 ≤ (v⁻¹).toReal - (u⁻¹).toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hv_top (ENNReal.inv_strictAnti.antitone hvu))
  have hα : 0 ≤ 1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal - (2 * n : ℝ) * (u⁻¹).toReal := by
    have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
    have h2nu : (2 * (n : ℝ)) * (u⁻¹).toReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left (toReal_inv_le_of_ge hn hu) h2n_pos.le).trans_eq
        (mul_inv_cancel₀ h2n_pos.ne')
    have h2n1_nn : 0 ≤ (2 * (n : ℝ)) - 1 := by
      linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
    linarith [mul_nonneg h2n1_nn (inv_toReal_nonneg v)]
  refine horizKakeyaExp_le_of_estimate hα
    (by positivity : 0 < 2 ^ ((v⁻¹).toReal - (u⁻¹).toReal) * C) fun F _ _ F_fun ↦ ?_
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hstep := mul_le_mul (card_horizDir_rpow_le (F := F) hn hdiff_nn)
    (horizTau_of_ge hn hu ▸ hdiag F F_fun) (finiteLpNorm_nonneg u _) (by positivity)
  refine (finiteLpNorm_le_card_rpow_mul hv1 hvu (horizKakeyaMaximal F_fun)).trans
    (hstep.trans_eq ?_)
  rw [show 1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal - (2 * n : ℝ) * (u⁻¹).toReal =
      ((2 * n : ℝ) - 1) * ((v⁻¹).toReal - (u⁻¹).toReal) + (1 - (u⁻¹).toReal) by ring,
    Real.rpow_add hq_pos]
  ring

end UpperBounds

/-! ### 4. Lower Bounds (`lem:Hn_lower_1`–`lem:Hn_lower_3`) and Exact Exponent (`thm:exact_Hn`) -/

section LowerBounds

private noncomputable def defaultHorizDir (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    HorizDir F n :=
  Projectivization.mk F (fun _ : Fin n ↦ (1 : F), 0) fun h ↦
    one_ne_zero (congrFun (congrArg Prod.fst h) ⟨0, hn⟩)

private lemma rpow_card_horizDir_ge {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : 0 ≤ α) :
    (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * α) ≤
      (Fintype.card (HorizDir F n) : ℝ) ^ α := by
  have hle : (Fintype.card F : ℝ) ^ ((2 * n : ℝ) - 1) ≤ (Fintype.card (HorizDir F n) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (le_card_horizDir (F := F) hn)
    push_cast at h; rwa [← Real.rpow_natCast, two_mul_sub_one_cast hn] at h
  rw [Real.rpow_mul (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hle hα

/-- `lem:Hn_lower_1`: `A_n(u, v) ≥ (2n - 1) / v` via the Dirac delta `δ_1`. -/
theorem lem_Hn_lower_1 {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ((2 * n : ℝ) - 1) * (v⁻¹).toReal ≤ horizKakeyaExp.{u_f} n u v := by
  refine le_horizKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let f : SymplecticHeisenberg F n → ℂ := fun z ↦ if z = 1 then 1 else 0
  have hfu : finiteLpNorm u f = 1 := by
    have hcongr : f = fun z ↦ if z ∈ ({1} : Finset (SymplecticHeisenberg F n)) then 1 else 0 := by
      ext z; simp [f]
    rw [hcongr,
      finiteLpNorm_indicator_finset_complex hu {1} (Or.inl (Finset.singleton_nonempty 1))]
    simp
  have hM : ∀ d : HorizDir F n, 1 ≤ horizKakeyaMaximal f d := fun d ↦ by
    have h1 : (1 : ℝ) = ‖f 1‖ := by simp [f]
    exact h1.trans_le ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (mem_horizLineOfDir_self 1 d)).trans (sum_horizLineOfDir_le_horizKakeyaMaximal f 1 d))
  have hMv : (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * (v⁻¹).toReal) ≤
      finiteLpNorm v (horizKakeyaMaximal f) := by
    have h1 : finiteLpNorm v (fun _ : HorizDir F n ↦ (1 : ℝ)) =
        (Fintype.card (HorizDir F n) : ℝ) ^ (v⁻¹).toReal := by
      have hcongr : (fun _ : HorizDir F n ↦ (1 : ℝ)) =
          fun d ↦ if d ∈ (Finset.univ : Finset (HorizDir F n)) then 1 else 0 := by ext d; simp
      rw [hcongr, finiteLpNorm_indicator_finset hv Finset.univ
        (Or.inl ⟨defaultHorizDir F hn, Finset.mem_univ _⟩), Finset.card_univ]
    have hm : finiteLpNorm v (fun _ : HorizDir F n ↦ (1 : ℝ)) ≤
        finiteLpNorm v (horizKakeyaMaximal f) := finiteLpNorm_mono_of_le fun d ↦ by
      rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (horizKakeyaMaximal_nonneg f d)]
      exact hM d
    exact (rpow_card_horizDir_ge (F := F) hn (inv_toReal_nonneg v)).trans (h1 ▸ hm)
  exact ⟨f, by rw [hfu]; exact zero_lt_one, by simpa [hfu] using hMv⟩

/-- `lem:Hn_lower_2`: `A_n(u, v) ≥ 1 - 1 / u` via the indicator `1_L` of a single line. -/
theorem lem_Hn_lower_2 {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 - (u⁻¹).toReal ≤ horizKakeyaExp.{u_f} n u v := by
  refine le_horizKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let d₀ := defaultHorizDir F hn
  let L := horizLineOfDir (1 : SymplecticHeisenberg F n) d₀
  let f : SymplecticHeisenberg F n → ℂ := fun z ↦ if z ∈ L then 1 else 0
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hfu : finiteLpNorm u f = (Fintype.card F : ℝ) ^ (u⁻¹).toReal := by
    rw [finiteLpNorm_indicator_finset_complex hu L (Or.inl ⟨1, mem_horizLineOfDir_self 1 d₀⟩),
      card_horizLineOfDir]
  have hM : (Fintype.card F : ℝ) ≤ horizKakeyaMaximal f d₀ := by
    calc (Fintype.card F : ℝ)
        = ∑ _z ∈ L, (1 : ℝ) := by
          rw [Finset.sum_const, card_horizLineOfDir, nsmul_eq_mul, mul_one]
      _ = ∑ z ∈ L, ‖f z‖ := Finset.sum_congr rfl fun z hz ↦ by simp [f, hz]
      _ ≤ horizKakeyaMaximal f d₀ := sum_horizLineOfDir_le_horizKakeyaMaximal f 1 d₀
  have hMv : (Fintype.card F : ℝ) ≤ finiteLpNorm v (horizKakeyaMaximal f) := by
    have htop : horizKakeyaMaximal f d₀ ≤ finiteLpNorm ∞ (horizKakeyaMaximal f) := by
      simpa [Real.norm_of_nonneg (horizKakeyaMaximal_nonneg f d₀)] using
        norm_apply_le_finiteLpNorm_top (horizKakeyaMaximal f) d₀
    exact (hM.trans htop).trans (finiteLpNorm_le_of_le hv le_top (horizKakeyaMaximal f))
  refine ⟨f, by rw [hfu]; positivity, ?_⟩
  rw [one_mul, hfu, ← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_one]; exact hMv

private lemma card_horizFan {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    [DecidableEq (SymplecticHeisenberg F n)] :
    (Finset.univ.biUnion (fun d : HorizDir F n ↦
        horizLineOfDir (1 : SymplecticHeisenberg F n) d)).card =
      Fintype.card F ^ (2 * n) := by
  let S := Finset.univ.biUnion (fun d : HorizDir F n ↦
    horizLineOfDir (1 : SymplecticHeisenberg F n) d)
  have h1_mem : (1 : SymplecticHeisenberg F n) ∈ S :=
    Finset.mem_biUnion.mpr ⟨defaultHorizDir F hn, Finset.mem_univ _, mem_horizLineOfDir_self _ _⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (HorizDir F n))
      (fun d ↦ (horizLineOfDir (1 : SymplecticHeisenberg F n) d).erase 1) := by
    intro d₁ _ d₂ _ hd
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hd ?_
    obtain ⟨hz1_ne, hz1_mem⟩ := Finset.mem_erase.mp hz₁
    obtain ⟨_, hz2_mem⟩ := Finset.mem_erase.mp hz₂
    obtain ⟨s₁, hs₁⟩ := mem_horizLineOfDir_iff.mp hz1_mem
    obtain ⟨s₂, hs₂⟩ := mem_horizLineOfDir_iff.mp hz2_mem
    have hs1_ne : s₁ ≠ 0 := by
      rintro rfl; exact hz1_ne (by simpa [SymplecticHeisenberg.ext_iff] using hs₁)
    have heq : (⟨s₁ • d₁.rep.1, s₁ • d₁.rep.2, 0⟩ : SymplecticHeisenberg F n) =
        ⟨s₂ • d₂.rep.1, s₂ • d₂.rep.2, 0⟩ := by simpa using hs₁.symm.trans hs₂
    have hsmul : (s₂ / s₁) • d₂.rep = d₁.rep := by
      ext i
      · have hx := congrFun (congrArg SymplecticHeisenberg.x heq) i
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [div_mul_eq_mul_div, ← hx]; field_simp
      · have hy := congrFun (congrArg SymplecticHeisenberg.y heq) i
        simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at hy ⊢
        rw [div_mul_eq_mul_div, ← hy]; field_simp
    rw [← Projectivization.mk_rep d₁, ← Projectivization.mk_rep d₂,
      Projectivization.mk_eq_mk_iff']
    exact ⟨s₂ / s₁, hsmul⟩
  have hSerase : S.erase 1 =
      Finset.univ.biUnion (fun d : HorizDir F n ↦
        (horizLineOfDir (1 : SymplecticHeisenberg F n) d).erase 1) := by
    ext z; simp only [S, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hz1, d, hd⟩ ↦ ⟨d, hz1, hd⟩, fun ⟨d, hz1, hd⟩ ↦ ⟨hz1, d, hd⟩⟩
  have hcard_erase : (S.erase 1).card = Fintype.card (HorizDir F n) * (Fintype.card F - 1) := by
    rw [hSerase, Finset.card_biUnion hdisj]
    have hterm : ∀ d : HorizDir F n,
        ((horizLineOfDir (1 : SymplecticHeisenberg F n) d).erase 1).card =
          Fintype.card F - 1 := fun d ↦ by
      rw [Finset.card_erase_of_mem (mem_horizLineOfDir_self _ _), card_horizLineOfDir]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc S.card = (S.erase 1).card + 1 := (Finset.card_erase_add_one h1_mem).symm
    _ = Fintype.card (HorizDir F n) * (Fintype.card F - 1) + 1 := by rw [hcard_erase]
    _ = Fintype.card F ^ (2 * n) - 1 + 1 := by rw [card_horizDir_mul_pred]
    _ = Fintype.card F ^ (2 * n) := Nat.sub_add_cancel (Nat.one_le_pow _ _ Fintype.card_pos)

/-- `lem:Hn_lower_3`: `A_n(u, v) ≥ 1 + (2n - 1) / v - 2n / u` via the fan `⋃_d L_{1, d}`. -/
theorem lem_Hn_lower_3 {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal - (2 * n : ℝ) * (u⁻¹).toReal ≤
      horizKakeyaExp.{u_f} n u v := by
  refine le_horizKakeyaExp_of_lower hu hv zero_lt_one fun F _ _ ↦ ?_
  classical
  let S : Finset (SymplecticHeisenberg F n) :=
    Finset.univ.biUnion (fun d : HorizDir F n ↦ horizLineOfDir 1 d)
  let f : SymplecticHeisenberg F n → ℂ := fun z ↦ if z ∈ S then 1 else 0
  have hq_pos : 0 < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_biUnion.mpr
    ⟨defaultHorizDir F hn, Finset.mem_univ _, mem_horizLineOfDir_self _ _⟩⟩
  have hfu : finiteLpNorm u f = (Fintype.card F : ℝ) ^ ((2 * n : ℝ) * (u⁻¹).toReal) := by
    rw [finiteLpNorm_indicator_finset_complex hu S (Or.inl hS_ne), card_horizFan hn,
      Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; push_cast; rfl
  have hM : ∀ d : HorizDir F n, (Fintype.card F : ℝ) ≤ horizKakeyaMaximal f d := fun d ↦ by
    have hsub : horizLineOfDir (1 : SymplecticHeisenberg F n) d ⊆ S :=
      Finset.subset_biUnion_of_mem _ (Finset.mem_univ d)
    calc (Fintype.card F : ℝ)
        = ∑ _z ∈ horizLineOfDir 1 d, (1 : ℝ) := by
          rw [Finset.sum_const, card_horizLineOfDir, nsmul_eq_mul, mul_one]
      _ = ∑ z ∈ horizLineOfDir 1 d, ‖f z‖ :=
          Finset.sum_congr rfl fun z hz ↦ by simp [f, hsub hz]
      _ ≤ horizKakeyaMaximal f d := sum_horizLineOfDir_le_horizKakeyaMaximal f 1 d
  have hMv : (Fintype.card F : ℝ) ^ (1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal) ≤
      finiteLpNorm v (horizKakeyaMaximal f) := by
    have h1 : finiteLpNorm v (fun _ : HorizDir F n ↦ (Fintype.card F : ℝ)) =
        (Fintype.card F : ℝ) * (Fintype.card (HorizDir F n) : ℝ) ^ (v⁻¹).toReal := by
      have hsmul : (fun _ : HorizDir F n ↦ (Fintype.card F : ℝ)) = (Fintype.card F : ℝ) •
          fun d ↦ if d ∈ (Finset.univ : Finset (HorizDir F n)) then 1 else 0 := by ext d; simp
      rw [hsmul, finiteLpNorm_smul, Real.norm_of_nonneg hq_pos.le,
        finiteLpNorm_indicator_finset hv Finset.univ
          (Or.inl ⟨defaultHorizDir F hn, Finset.mem_univ _⟩), Finset.card_univ]
    have hm : finiteLpNorm v (fun _ : HorizDir F n ↦ (Fintype.card F : ℝ)) ≤
        finiteLpNorm v (horizKakeyaMaximal f) := finiteLpNorm_mono_of_le fun d ↦ by
      rw [Real.norm_of_nonneg hq_pos.le, Real.norm_of_nonneg (horizKakeyaMaximal_nonneg f d)]
      exact hM d
    calc (Fintype.card F : ℝ) ^ (1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal)
        = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (((2 * n : ℝ) - 1) * (v⁻¹).toReal) := by
          rw [Real.rpow_add hq_pos, Real.rpow_one]
      _ ≤ (Fintype.card F : ℝ) * (Fintype.card (HorizDir F n) : ℝ) ^ (v⁻¹).toReal :=
          mul_le_mul_of_nonneg_left (rpow_card_horizDir_ge (F := F) hn (inv_toReal_nonneg v))
            hq_pos.le
      _ ≤ finiteLpNorm v (horizKakeyaMaximal f) := h1 ▸ hm
  refine ⟨f, by rw [hfu]; positivity, ?_⟩
  rw [one_mul, hfu, ← Real.rpow_add hq_pos,
    show 1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal - (2 * n : ℝ) * (u⁻¹).toReal +
      (2 * n : ℝ) * (u⁻¹).toReal = 1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal by ring]
  exact hMv

/-- **Theorem `thm:exact_Hn` (`\eqref{eq:An}`)**: for all `1 ≤ n` and `1 ≤ u, v ≤ ∞`,
`A_n(u, v) = max ((2n - 1) / v, 1 - 1 / u, 1 + (2n - 1) / v - 2n / u)`. -/
theorem thm_exact_Hn {n : ℕ} (hn : 1 ≤ n) {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    horizKakeyaExp.{u_f} n u v =
      max (((2 * n : ℝ) - 1) * (v⁻¹).toReal)
        (max (1 - (u⁻¹).toReal)
          (1 + ((2 * n : ℝ) - 1) * (v⁻¹).toReal - (2 * n : ℝ) * (u⁻¹).toReal)) := by
  refine le_antisymm ?_ ?_
  · by_cases hu2n : u ≤ (2 * n : ℝ≥0∞)
    · by_cases hvu : v ≤ u
      · exact (lem_Hn_upper_1 hn hv hvu hu2n).trans (le_max_left _ _)
      · have huv : u ≤ v := le_of_not_ge hvu
        by_cases hslope : ((2 * n : ℝ) - 1) * (v⁻¹).toReal ≤ 1 - (u⁻¹).toReal
        · exact (lem_Hn_upper_5 hn hu hu2n hv hslope).trans
            (le_max_of_le_right (le_max_left _ _))
        · have hslope_gt : 1 - (u⁻¹).toReal ≤ ((2 * n : ℝ) - 1) * (v⁻¹).toReal :=
            le_of_not_ge hslope
          have h2n1_pos : 0 < 2 * (n : ℝ) - 1 := by
            linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
          rcases eq_or_lt_of_le hu with rfl | hu_gt1
          · exact (lem_Hn_upper_1_one hn hv).trans (le_max_left _ _)
          · rcases eq_or_lt_of_le hu2n with rfl | hu_lt2n
            · have hv_inv : (2 * (n : ℝ))⁻¹ ≤ (v⁻¹).toReal := by
                have h2n_inv : (((2 * n : ℝ≥0∞))⁻¹).toReal = (2 * (n : ℝ))⁻¹ := by
                  rw [ENNReal.toReal_inv, two_mul_natCast_ennreal, ENNReal.toReal_natCast]
                  push_cast; rfl
                rw [h2n_inv] at hslope_gt
                have h1 : (2 * (n : ℝ)) - 1 ≤
                    ((2 * (n : ℝ)) * (v⁻¹).toReal) * ((2 * (n : ℝ)) - 1) := by
                  calc (2 * (n : ℝ)) - 1 = (2 * (n : ℝ)) * (1 - (2 * (n : ℝ))⁻¹) := by
                        have : (2 * (n : ℝ)) ≠ 0 := by positivity
                        field_simp
                    _ ≤ (2 * (n : ℝ)) * (((2 * (n : ℝ)) - 1) * (v⁻¹).toReal) :=
                        mul_le_mul_of_nonneg_left hslope_gt (by positivity)
                    _ = ((2 * (n : ℝ)) * (v⁻¹).toReal) * ((2 * (n : ℝ)) - 1) := by ring
                rw [inv_le_iff_one_le_mul₀' (by positivity)]
                exact le_of_mul_le_mul_right (by linarith [h1]) h2n1_pos
              have hvu' : v ≤ (2 * n : ℝ≥0∞) := by
                rw [← ENNReal.inv_le_inv, ← ofReal_toReal_inv hv, two_mul_natCast_ennreal,
                  two_mul_natCast_inv hn]
                exact ENNReal.ofReal_le_ofReal hv_inv
              exact (lem_Hn_upper_1 hn hv hvu' le_rfl).trans (le_max_left _ _)
            · have hslope' : ((2 * (n : ℝ)) - 1)⁻¹ * (1 - (u⁻¹).toReal) ≤ (v⁻¹).toReal := by
                rw [inv_mul_le_iff₀ h2n1_pos]; exact hslope_gt
              exact (lem_Hn_upper_4 hn hu_gt1 hu_lt2n huv hslope').trans (le_max_left _ _)
    · have hu2n' : (2 * n : ℝ≥0∞) ≤ u := le_of_not_ge hu2n
      by_cases huv : u ≤ v
      · exact (lem_Hn_upper_2 hn hu2n' huv).trans (le_max_of_le_right (le_max_left _ _))
      · exact (lem_Hn_upper_3 hn hu2n' hv (le_of_not_ge huv)).trans
          (le_max_of_le_right (le_max_right _ _))
  · exact max_le (lem_Hn_lower_1 hn hu hv)
      (max_le (lem_Hn_lower_2 hn hu hv) (lem_Hn_lower_3 hn hu hv))

end LowerBounds

end Papers.arxiv_2603_02111
