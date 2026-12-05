module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Funano, "Some universal inequalities
   for Dirichlet eigenvalues of the Laplacian on a Euclidean convex domain", arXiv:2604.11114v1,
   https://arxiv.org/abs/2604.11114v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11114.OrthotopeLemmas
public import PaperLib.Analysis.Spectral.DirichletMaxMin.BallInradius
public import PaperLib.Analysis.Spectral.DirichletMaxMin.BerezinLiYau
public import PaperLib.Analysis.Spectral.DirichletMaxMin.HerschProtter
public import PaperLib.Geometry.Convex.OrthotopeSandwich

/-!
# Main Universal Eigenvalue Inequalities for Convex Domains (`arXiv:2604.11114`)

Main results and preliminaries for Kei Funano's *"Some universal inequalities for Dirichlet
eigenvalues of the Laplacian on a Euclidean convex domain"* (`arXiv:2604.11114`), proved under
standard Lean axioms.

## Main declarations

* Preliminaries: open and closed Hatcher orthotope sandwich lemmas (`lemma2_1_hatcher`,
  `lemma2_1_hatcher_closed`, `lemma2_1_hatcher_closure`), `domain_monotonicity`,
  `eq2_1_inradius_upper`, `theorem2_2_hersch_protter`, and `theorem2_3_berezin_li_yau`.
* `theorem1_1_explicit` and `theorem1_1`: universal upper bound
  `λ_k(Ω) ≤ thm1_1Const n * (k / l)^{2/n} * λ_l(Ω)` for every nonempty bounded open convex
  domain `Ω ⊆ ℝ^n` (`n ≥ 1`) and `1 ≤ l ≤ k`.
* `theorem1_2_explicit` and `theorem1_2`: universal lower bound
  `betaConst n * (k / l)^{2/n} * λ_l(Ω) ≤ λ_k(Ω)` under `alphaConst n * λ₁(Ω) < λ_l(Ω)`.
* `counterexampleRect`, `dirichletVariationalEigenvalue_counterexampleRect_one`,
  `dirichletVariationalEigenvalue_counterexampleRect_k`, and `not_unconditional_lower_universal`:
  the planar strip rectangles `Ω_k = (0, k) × (0, 1)` showing that no unconditional lower
  universal inequality holds without a spectral gap hypothesis above `λ₁`.
* `dirichletEigenvalueMultiplicity` and `corollary1_3`: upper bound on Dirichlet eigenvalue
  multiplicities above `alphaConst n * λ₁(Ω)`.
* Non-vacuity and joint-satisfiability witnesses on `unitSquareDomain` and in arbitrary dimension
  `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2604_11114

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace

/-! ### Preliminaries: Orthotope Sandwich, Domain Monotonicity, Inradius, and Volume Bounds -/

section Preliminaries

/-- **Hatcher's orthotope sandwich (open-domain form)**: every nonempty bounded open convex
domain `Ω ⊆ ℝ^n` (`n ≥ 1`) admits an affine Euclidean isometry `e` and positive semi-axes
`a : Fin n → ℝ` such that `orthotopeOpen (a / √n) ≤ mapOpen e Ω ≤ orthotopeOpen (a * n)`. -/
theorem lemma2_1_hatcher {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧
      Convex.orthotopeOpen (fun i ↦ a i / Real.sqrt n) ≤ TauCeti.PDE.mapOpen e Ω ∧
      TauCeti.PDE.mapOpen e Ω ≤ Convex.orthotopeOpen (fun i ↦ a i * (n : ℝ)) :=
  Convex.exists_affineIsometryEquiv_orthotopeOpen_sandwich hn hne hconv hbd

/-- **Hatcher's orthotope sandwich (compact-body closed form)**: every compact convex body `K`
with nonempty interior in `ℝ^n` (`n ≥ 1`) admits an affine Euclidean isometry `e` and positive
semi-axes `a : Fin n → ℝ` such that `orthotopeClosed (a / √n) ⊆ e '' K ⊆ orthotopeClosed (a * n)`.
-/
theorem lemma2_1_hatcher_closed {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧
      Convex.orthotopeClosed (fun i ↦ a i / Real.sqrt n) ⊆ e '' K ∧
      e '' K ⊆ Convex.orthotopeClosed (fun i ↦ a i * (n : ℝ)) :=
  Convex.exists_affineIsometryEquiv_orthotopeClosed_sandwich hn hK_conv hK_comp hK_int

/-- **Hatcher's orthotope sandwich (closure form)**: for every nonempty bounded open convex domain
`Ω ⊆ ℝ^n` (`n ≥ 1`), the closure `closure Ω` is sandwiched between `orthotopeClosed (a / √n)` and
`orthotopeClosed (a * n)` after an affine Euclidean isometry `e`. -/
theorem lemma2_1_hatcher_closure {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧
      Convex.orthotopeClosed (fun i ↦ a i / Real.sqrt n) ⊆
        e '' closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      e '' closure (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆
        Convex.orthotopeClosed (fun i ↦ a i * (n : ℝ)) :=
  lemma2_1_hatcher_closed hn hconv.closure hbd.isCompact_closure
    (hne.mono (interior_maximal subset_closure Ω.isOpen))

/-- **Domain monotonicity for variational Dirichlet eigenvalues**: if `Ω₁ ≤ Ω₂` with `Ω₁`
nonempty, then `λ_k(Ω₂) ≤ λ_k(Ω₁)` for all `k`. -/
theorem domain_monotonicity {n : ℕ}
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin n))}
    (hsub : Ω₁ ≤ Ω₂) (hne₁ : (Ω₁ : Set (EuclideanSpace ℝ (Fin n))).Nonempty) (k : ℕ) :
    dirichletVariationalEigenvalue Ω₂ k ≤ dirichletVariationalEigenvalue Ω₁ k :=
  TauCeti.PDE.dirichletVariationalEigenvalue_anti_domain hsub hne₁ k

/-- **Inscribed-ball inradius upper bound**: for `n ≥ 1` and any nonempty bounded open set
`Ω ⊆ ℝ^n`, `λ₁(Ω) ≤ (j_{n/2 - 1, 1} / inradius Ω)^2`. -/
theorem eq2_1_inradius_upper {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    dirichletVariationalEigenvalue Ω 1 ≤
      (Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 / inradius Ω) ^ 2 := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  exact DirichletLaplacian.dirichletVariationalEigenvalue_one_le_besselJOrderZero_div_inradius_sq
    hbd hne

/-- **Hersch–Protter lower bound**: for `n ≥ 1` and every nonempty bounded open convex domain
`Ω ⊆ ℝ^n`, `π^2 / (4 * inradius Ω ^ 2) ≤ λ₁(Ω)`. -/
theorem theorem2_2_hersch_protter {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Real.pi ^ 2 / (4 * inradius Ω ^ 2) ≤ dirichletVariationalEigenvalue Ω 1 := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  exact DirichletLaplacian.hersch_protter_dirichletVariationalEigenvalue_one hbd hne hconv

/-- **Berezin–Li–Yau lower bound**: for `n ≥ 1`, every nonempty bounded open set `Ω ⊆ ℝ^n`, and
every `k ≥ 1`, `((2π)^2 n / (n + 2)) * (k / (ω_n * vol Ω))^{2/n} ≤ λ_k(Ω)`. -/
theorem theorem2_3_berezin_li_yau {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {k : ℕ} (hk : 1 ≤ k) :
    ((2 * Real.pi) ^ 2 * (n : ℝ) / ((n : ℝ) + 2)) *
        ((k : ℝ) / (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) ^ ((2 : ℝ) / (n : ℝ)) ≤
      dirichletVariationalEigenvalue Ω k := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  exact DirichletLaplacian.berezin_li_yau_dirichletVariationalEigenvalue hbd hne hk

end Preliminaries

/-! ### Universal Upper and Lower Eigenvalue Ratio Inequalities -/

section MainUniversalInequalities

private theorem sandwich_eigenvalue_bounds {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n))
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i)
    (hinner : Convex.orthotopeOpen (fun i ↦ a i / Real.sqrt n) ≤ TauCeti.PDE.mapOpen e Ω)
    (houter : TauCeti.PDE.mapOpen e Ω ≤ Convex.orthotopeOpen (fun i ↦ a i * (n : ℝ)))
    (m : ℕ) :
    dirichletVariationalEigenvalue Ω m ≤
        (n : ℝ) * dirichletVariationalEigenvalue (Convex.orthotopeOpen a) m ∧
      dirichletVariationalEigenvalue (Convex.orthotopeOpen a) m ≤
        (n : ℝ) ^ 2 * dirichletVariationalEigenvalue Ω m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.mpr hsqrt_pos
  let R : Opens (EuclideanSpace ℝ (Fin n)) := Convex.orthotopeOpen a
  have hR_inner :
      TauCeti.PDE.scaleOpen (Real.sqrt n)⁻¹ hinv_pos R =
        Convex.orthotopeOpen (fun i ↦ a i / Real.sqrt n) := by
    rw [Convex.scaleOpen_orthotopeOpen]
    congr 1
    funext i
    ring
  have hR_outer :
      TauCeti.PDE.scaleOpen (n : ℝ) hn_pos R =
        Convex.orthotopeOpen (fun i ↦ a i * (n : ℝ)) := by
    rw [Convex.scaleOpen_orthotopeOpen]
    congr 1
    funext i
    ring
  have hinner_ne :
      (Convex.orthotopeOpen (fun i ↦ a i / Real.sqrt n) :
        Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
    Convex.nonempty_orthotopeOpen fun i ↦ div_pos (ha i) hsqrt_pos
  have hmap_ne : (TauCeti.PDE.mapOpen e Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨e x, ?_⟩
    rw [TauCeti.PDE.coe_mapOpen]
    exact ⟨x, hx, rfl⟩
  have hupper :
      dirichletVariationalEigenvalue Ω m ≤ (n : ℝ) * dirichletVariationalEigenvalue R m := by
    calc
      dirichletVariationalEigenvalue Ω m
          = dirichletVariationalEigenvalue (TauCeti.PDE.mapOpen e Ω) m :=
            (DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen e Ω m).symm
      _ ≤ dirichletVariationalEigenvalue
            (Convex.orthotopeOpen (fun i ↦ a i / Real.sqrt n)) m :=
          domain_monotonicity hinner hinner_ne m
      _ = dirichletVariationalEigenvalue
            (TauCeti.PDE.scaleOpen (Real.sqrt n)⁻¹ hinv_pos R) m := by
          rw [hR_inner]
      _ = dirichletVariationalEigenvalue R m / ((Real.sqrt n)⁻¹) ^ 2 :=
          DirichletLaplacian.dirichletVariationalEigenvalue_scaleOpen _ hinv_pos R m
      _ = (n : ℝ) * dirichletVariationalEigenvalue R m := by
          have hsq : ((Real.sqrt n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
            rw [inv_pow, Real.sq_sqrt hn_pos.le]
          rw [hsq, div_inv_eq_mul, mul_comm]
  have hlower :
      dirichletVariationalEigenvalue R m ≤ (n : ℝ) ^ 2 * dirichletVariationalEigenvalue Ω m := by
    have houter_le :
        dirichletVariationalEigenvalue (Convex.orthotopeOpen (fun i ↦ a i * (n : ℝ))) m ≤
          dirichletVariationalEigenvalue (TauCeti.PDE.mapOpen e Ω) m :=
      domain_monotonicity houter hmap_ne m
    rw [← hR_outer, DirichletLaplacian.dirichletVariationalEigenvalue_scaleOpen,
      DirichletLaplacian.dirichletVariationalEigenvalue_mapOpen] at houter_le
    have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    exact (div_le_iff₀' hnsq_pos).mp houter_le
  exact ⟨hupper, hlower⟩

/-- **Universal upper eigenvalue ratio bound on convex domains (explicit constant)**: for `n ≥ 1`,
any nonempty bounded open convex domain `Ω ⊆ ℝ^n`, and any `1 ≤ l ≤ k`,
`λ_k(Ω) ≤ thm1_1Const n * (k / l)^{2/n} * λ_l(Ω)`. -/
theorem theorem1_1_explicit {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    dirichletVariationalEigenvalue Ω k ≤
      thm1_1Const n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        dirichletVariationalEigenvalue Ω l := by
  obtain ⟨e, a, ha, hinner, houter⟩ := lemma2_1_hatcher hn hne hbd hconv
  let R : Opens (EuclideanSpace ℝ (Fin n)) := Convex.orthotopeOpen a
  have hR : IsOpenOrthotope R := isOpenOrthotope_orthotopeOpen ha
  have hk_bd := (sandwich_eigenvalue_bounds hn hne e ha hinner houter k).1
  have hl_bd := (sandwich_eigenvalue_bounds hn hne e ha hinner houter l).2
  have hortho := lemma3_1_orthotope hn hR hl hlk
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hfactor_nonneg :
      0 ≤ lem3_1Const n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by
    have := lem3_1Const_pos hn
    positivity
  calc
    dirichletVariationalEigenvalue Ω k
        ≤ (n : ℝ) * dirichletVariationalEigenvalue R k := hk_bd
    _ ≤ (n : ℝ) * (lem3_1Const n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue R l) :=
        mul_le_mul_of_nonneg_left hortho hn_nonneg
    _ ≤ (n : ℝ) * (lem3_1Const n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          ((n : ℝ) ^ 2 * dirichletVariationalEigenvalue Ω l)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl_bd hfactor_nonneg) hn_nonneg
    _ = ((n : ℝ) ^ 3 * lem3_1Const n) * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue Ω l := by ring
    _ = thm1_1Const n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue Ω l := by
        rw [thm1_1Const_eq_mul_lem3_1Const]

/-- **Universal upper eigenvalue ratio bound on convex domains**: for every dimension `n ≥ 1`,
there exists `c_n > 0` (namely `thm1_1Const n`) such that every nonempty bounded open convex
domain `Ω ⊆ ℝ^n` and indices `1 ≤ l ≤ k` satisfy `λ_k(Ω) ≤ c_n * (k / l)^{2/n} * λ_l(Ω)`. -/
theorem theorem1_1 (n : ℕ) (hn : 1 ≤ n) :
    ∃ c_n : ℝ, 0 < c_n ∧ c_n = thm1_1Const n ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))),
        (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ k l : ℕ, 1 ≤ l → l ≤ k →
          dirichletVariationalEigenvalue Ω k ≤
            c_n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
              dirichletVariationalEigenvalue Ω l :=
  ⟨thm1_1Const n, thm1_1Const_pos hn, rfl,
    fun _ hne hbd hconv _ _ hl hlk ↦ theorem1_1_explicit hn hne hbd hconv hl hlk⟩

/-- **Universal lower eigenvalue ratio bound above the spectral gap (explicit constants)**: for
`n ≥ 1`, any nonempty bounded open convex domain `Ω ⊆ ℝ^n`, and any `1 ≤ l ≤ k`, if
`alphaConst n * λ₁(Ω) < λ_l(Ω)`, then `betaConst n * (k / l)^{2/n} * λ_l(Ω) ≤ λ_k(Ω)`. -/
theorem theorem1_2_explicit {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    (hgt : alphaConst n * dirichletVariationalEigenvalue Ω 1 <
      dirichletVariationalEigenvalue Ω l) :
    betaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
        dirichletVariationalEigenvalue Ω l ≤
      dirichletVariationalEigenvalue Ω k := by
  obtain ⟨e, a, ha, hinner, houter⟩ := lemma2_1_hatcher hn hne hbd hconv
  let R : Opens (EuclideanSpace ℝ (Fin n)) := Convex.orthotopeOpen a
  have hR : IsOpenOrthotope R := isOpenOrthotope_orthotopeOpen ha
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1_bd := (sandwich_eigenvalue_bounds hn hne e ha hinner houter 1).2
  have hl_bd := (sandwich_eigenvalue_bounds hn hne e ha hinner houter l).1
  have hk_bd := (sandwich_eigenvalue_bounds hn hne e ha hinner houter k).2
  have hgt_R :
      lem3_2AlphaConst n * dirichletVariationalEigenvalue R 1 <
        dirichletVariationalEigenvalue R l := by
    have hmul_lt :
        (n : ℝ) * (lem3_2AlphaConst n * dirichletVariationalEigenvalue R 1) <
          (n : ℝ) * dirichletVariationalEigenvalue R l := by
      have hα_pos : 0 < lem3_2AlphaConst n := lem3_2AlphaConst_pos hn
      calc
        (n : ℝ) * (lem3_2AlphaConst n * dirichletVariationalEigenvalue R 1)
            ≤ (n : ℝ) * (lem3_2AlphaConst n *
                ((n : ℝ) ^ 2 * dirichletVariationalEigenvalue Ω 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1_bd hα_pos.le) hn_pos.le
        _ = (lem3_2AlphaConst n * (n : ℝ) ^ 3) * dirichletVariationalEigenvalue Ω 1 := by ring
        _ = alphaConst n * dirichletVariationalEigenvalue Ω 1 := by
              rw [alphaConst_eq_lem3_2AlphaConst_mul]
        _ < dirichletVariationalEigenvalue Ω l := hgt
        _ ≤ (n : ℝ) * dirichletVariationalEigenvalue R l := hl_bd
    exact lt_of_mul_lt_mul_left hmul_lt hn_pos.le
  have hortho := lemma3_2_orthotope hn hR hl hlk hgt_R
  have hfactor_nonneg :
      0 ≤ lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) := by
    have := lem3_2BetaConst_pos hn
    positivity
  have hscaled :
      lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue Ω l ≤
        (n : ℝ) ^ 3 * dirichletVariationalEigenvalue Ω k := by
    calc
      lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue Ω l
          ≤ lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
              ((n : ℝ) * dirichletVariationalEigenvalue R l) :=
            mul_le_mul_of_nonneg_left hl_bd hfactor_nonneg
      _ = (n : ℝ) * (lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
            dirichletVariationalEigenvalue R l) := by ring
      _ ≤ (n : ℝ) * dirichletVariationalEigenvalue R k :=
            mul_le_mul_of_nonneg_left hortho hn_pos.le
      _ ≤ (n : ℝ) * ((n : ℝ) ^ 2 * dirichletVariationalEigenvalue Ω k) :=
            mul_le_mul_of_nonneg_left hk_bd hn_pos.le
      _ = (n : ℝ) ^ 3 * dirichletVariationalEigenvalue Ω k := by ring
  have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hdiv := div_le_div_of_nonneg_right hscaled hn3_pos.le
  have hlhs :
      (lem3_2BetaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue Ω l) / (n : ℝ) ^ 3 =
        betaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
          dirichletVariationalEigenvalue Ω l := by
    rw [betaConst_eq_lem3_2BetaConst_div]
    ring
  have hrhs :
      ((n : ℝ) ^ 3 * dirichletVariationalEigenvalue Ω k) / (n : ℝ) ^ 3 =
        dirichletVariationalEigenvalue Ω k := by
    field_simp [hn3_pos.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/-- **Universal lower eigenvalue ratio bound above the spectral gap**: for every dimension
`n ≥ 1`, there exist `α_n, β_n > 0` (namely `alphaConst n` and `betaConst n`) such that for any
nonempty bounded open convex domain `Ω ⊆ ℝ^n` and `1 ≤ l ≤ k` satisfying `α_n * λ₁(Ω) < λ_l(Ω)`,
one has `β_n * (k / l)^{2/n} * λ_l(Ω) ≤ λ_k(Ω)`. -/
theorem theorem1_2 (n : ℕ) (hn : 1 ≤ n) :
    ∃ α_n β_n : ℝ, 0 < α_n ∧ 0 < β_n ∧
      α_n = alphaConst n ∧ β_n = betaConst n ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin n))),
        (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty →
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        ∀ k l : ℕ, 1 ≤ l → l ≤ k →
          α_n * dirichletVariationalEigenvalue Ω 1 < dirichletVariationalEigenvalue Ω l →
          β_n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
              dirichletVariationalEigenvalue Ω l ≤
            dirichletVariationalEigenvalue Ω k :=
  ⟨alphaConst n, betaConst n, alphaConst_pos hn, betaConst_pos hn, rfl, rfl,
    fun _ hne hbd hconv _ _ hl hlk hgt ↦ theorem1_2_explicit hn hne hbd hconv hl hlk hgt⟩

end MainUniversalInequalities

/-! ### Counterexample to an Unconditional Lower Universal Inequality -/

section Counterexample

/-- The open planar rectangle `Ω_k = (0, k) × (0, 1) ⊆ ℝ²` used to refute an unconditional
lower universal eigenvalue bound. -/
def counterexampleRect (k : ℕ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  boxDomain ![0, 0] ![(k : ℝ), 1]

/-- Definitional expansion of `counterexampleRect`. -/
theorem counterexampleRect_def (k : ℕ) :
    counterexampleRect k = boxDomain ![0, 0] ![(k : ℝ), 1] := by
  rfl

private theorem counterexampleRect_bounds {k : ℕ} (hk : 1 ≤ k) :
    ∀ i : Fin 2, (![(0 : ℝ), 0] i) < (![(k : ℝ), 1] i) := by
  intro i
  fin_cases i
  · exact Nat.cast_pos.mpr hk
  · exact zero_lt_one

private theorem counterexampleRect_mode_sum (k : ℕ) (m : Fin 2 → ℕ) :
    ∑ i : Fin 2, ((m i : ℝ) * Real.pi / (![(k : ℝ), 1] i - ![0, 0] i)) ^ 2 =
      (((m 0 : ℝ) / (k : ℝ)) ^ 2 + (m 1 : ℝ) ^ 2) * Real.pi ^ 2 := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, div_one]
  ring

private theorem counterexampleRect_sublevel_subset_Icc {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : r < 2 * Real.pi ^ 2) :
    {m : Fin 2 → ℕ | (∀ i, 0 < m i) ∧
        ∑ i : Fin 2, ((m i : ℝ) * Real.pi / (![(k : ℝ), 1] i - ![0, 0] i)) ^ 2 ≤ r} ⊆
      (fun j : ℕ ↦ ![j, 1]) '' Set.Icc 1 (k - 1) := by
  rintro m ⟨hm_pos, hle⟩
  rw [counterexampleRect_mode_sum] at hle
  have hlt : (((m 0 : ℝ) / (k : ℝ)) ^ 2 + (m 1 : ℝ) ^ 2) * Real.pi ^ 2 < 2 * Real.pi ^ 2 :=
    hle.trans_lt hr
  have hsum_lt : ((m 0 : ℝ) / (k : ℝ)) ^ 2 + (m 1 : ℝ) ^ 2 < 2 :=
    lt_of_mul_lt_mul_right hlt (sq_nonneg Real.pi)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hm0_pos : (0 : ℝ) < (m 0 : ℝ) / (k : ℝ) :=
    div_pos (Nat.cast_pos.mpr (hm_pos 0)) hk_pos
  have hm1_pos : 1 ≤ m 1 := hm_pos 1
  have hm1 : m 1 = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ m 1 := by exact_mod_cast (by omega : 2 ≤ m 1)
    nlinarith [sq_pos_of_pos hm0_pos]
  have hm0_lt_k : m 0 < k := by
    rw [hm1] at hsum_lt
    have hsq_lt : ((m 0 : ℝ) / (k : ℝ)) ^ 2 < 1 := by norm_num at hsum_lt; linarith
    have hdiv_lt : (m 0 : ℝ) / (k : ℝ) < 1 := by nlinarith
    have : (m 0 : ℝ) < k := (div_lt_one hk_pos).mp hdiv_lt
    exact_mod_cast this
  refine ⟨m 0, ⟨hm_pos 0, Nat.le_sub_one_of_lt hm0_lt_k⟩, ?_⟩
  ext i
  fin_cases i <;> simp [hm1]

private theorem dirichletCountingLe_counterexampleRect_two_pi_sq {k : ℕ} (hk : 1 ≤ k) :
    dirichletCountingLe (counterexampleRect k) (2 * Real.pi ^ 2) = k := by
  have hab := counterexampleRect_bounds hk
  rw [counterexampleRect_def, TauCeti.PDE.boxDomain_eq_openBox,
    TauCeti.PDE.dirichletCountingLe_openBox_eq_ncard hab (2 * Real.pi ^ 2)]
  have hset :
      {m : Fin 2 → ℕ | (∀ i, 0 < m i) ∧
          ∑ i : Fin 2, ((m i : ℝ) * Real.pi / (![(k : ℝ), 1] i - ![0, 0] i)) ^ 2 ≤
            2 * Real.pi ^ 2} =
        (fun j : ℕ ↦ ![j, 1]) '' Set.Icc 1 k := by
    ext m
    simp only [mem_ofPred_eq, mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨hm_pos, hle⟩
      rw [counterexampleRect_mode_sum] at hle
      have hsum_le : ((m 0 : ℝ) / (k : ℝ)) ^ 2 + (m 1 : ℝ) ^ 2 ≤ 2 :=
        le_of_mul_le_mul_right hle (sq_pos_of_pos Real.pi_pos)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hm0_pos : (0 : ℝ) < (m 0 : ℝ) / (k : ℝ) :=
        div_pos (Nat.cast_pos.mpr (hm_pos 0)) hk_pos
      have hm1_pos : 1 ≤ m 1 := hm_pos 1
      have hm1 : m 1 = 1 := by
        by_contra hne
        have h2 : (2 : ℝ) ≤ m 1 := by exact_mod_cast (by omega : 2 ≤ m 1)
        nlinarith [sq_pos_of_pos hm0_pos]
      have hm0_le_k : m 0 ≤ k := by
        rw [hm1] at hsum_le
        have hsq_le : ((m 0 : ℝ) / (k : ℝ)) ^ 2 ≤ 1 := by norm_num at hsum_le; linarith
        have hdiv_le : (m 0 : ℝ) / (k : ℝ) ≤ 1 := by nlinarith
        have : (m 0 : ℝ) ≤ k := (div_le_one hk_pos).mp hdiv_le
        exact_mod_cast this
      refine ⟨m 0, ⟨hm_pos 0, hm0_le_k⟩, ?_⟩
      ext i
      fin_cases i <;> simp [hm1]
    · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
      refine ⟨fun i ↦ by fin_cases i; exacts [hj1, zero_lt_one], ?_⟩
      rw [counterexampleRect_mode_sum]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, one_pow]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hjk' : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
      have hdiv_le : (j : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hjk'
      have hsq_le : ((j : ℝ) / (k : ℝ)) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ (j : ℝ) / (k : ℝ) := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Real.pi)
  have hinj : Function.Injective (fun j : ℕ ↦ (![j, 1] : Fin 2 → ℕ)) :=
    fun _ _ h ↦ by simpa using congrFun h 0
  rw [hset, Set.ncard_image_of_injective _ hinj, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Nat.card_Icc]
  omega

/-- Exact first Dirichlet eigenvalue on `Ω_k = (0, k) × (0, 1)`:
`λ₁(Ω_k) = π² (1 + 1 / k²)`. -/
theorem dirichletVariationalEigenvalue_counterexampleRect_one {k : ℕ} (hk : 1 ≤ k) :
    dirichletVariationalEigenvalue (counterexampleRect k) 1 =
      Real.pi ^ 2 * (1 + 1 / (k : ℝ) ^ 2) := by
  rw [counterexampleRect_def,
    TauCeti.PDE.dirichletVariationalEigenvalue_rect_one (Nat.cast_pos.mpr hk) zero_lt_one]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]
  ring

/-- Exact `k`-th Dirichlet eigenvalue on `Ω_k = (0, k) × (0, 1)`:
`λ_k(Ω_k) = 2 π²`. -/
theorem dirichletVariationalEigenvalue_counterexampleRect_k {k : ℕ} (hk : 1 ≤ k) :
    dirichletVariationalEigenvalue (counterexampleRect k) k = 2 * Real.pi ^ 2 := by
  have hab := counterexampleRect_bounds hk
  have hR : IsOpenOrthotope (counterexampleRect k) := by
    rw [counterexampleRect_def]
    exact isOpenOrthotope_boxDomain hab
  have hbd := hR.isBounded
  have hne := hR.nonempty
  have hle : dirichletVariationalEigenvalue (counterexampleRect k) k ≤ 2 * Real.pi ^ 2 := by
    rw [dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded hbd hne hk,
      dirichletCountingLe_counterexampleRect_two_pi_sq hk]
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  let lam : ℝ := dirichletVariationalEigenvalue (counterexampleRect k) k
  have hk_le_count : k ≤ dirichletCountingLe (counterexampleRect k) lam :=
    (dirichletVariationalEigenvalue_le_iff_le_dirichletCountingLe_of_isBounded hbd hne hk lam).mp
      le_rfl
  have hcount_le : dirichletCountingLe (counterexampleRect k) lam ≤ k - 1 := by
    rw [counterexampleRect_def, TauCeti.PDE.boxDomain_eq_openBox,
      TauCeti.PDE.dirichletCountingLe_openBox_eq_ncard hab]
    have hinj : Function.Injective (fun j : ℕ ↦ (![j, 1] : Fin 2 → ℕ)) :=
      fun _ _ h ↦ by simpa using congrFun h 0
    have hfin : ((fun j : ℕ ↦ ![j, 1]) '' Set.Icc 1 (k - 1)).Finite :=
      (Set.finite_Icc 1 (k - 1)).image _
    have hcard_le := Set.ncard_le_ncard (counterexampleRect_sublevel_subset_Icc hk hlt) hfin
    rw [Set.ncard_image_of_injective _ hinj, ← Finset.coe_Icc, Set.ncard_coe_finset,
      Nat.card_Icc] at hcard_le
    exact hcard_le.trans (by omega)
  omega

/-- **Refutation of an unconditional lower universal bound**: even in dimension two, there is no
universal constant `β > 0` such that `β (k / l)^{2/2} λ_l(Ω) ≤ λ_k(Ω)` holds for all nonempty
bounded open convex domains `Ω ⊆ ℝ²` and all `1 ≤ l ≤ k` without a threshold assumption on `λ_l`.
-/
theorem not_unconditional_lower_universal :
    ¬ ∃ β : ℝ, 0 < β ∧
      ∀ (Ω : Opens (EuclideanSpace ℝ (Fin 2))),
        (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty →
        Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
        ∀ k l : ℕ, 1 ≤ l → l ≤ k →
          β * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / 2) *
              dirichletVariationalEigenvalue Ω l ≤
            dirichletVariationalEigenvalue Ω k := by
  rintro ⟨β, hβ_pos, hbound⟩
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max (2 / β) 1)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < k := (le_max_right (2 / β) 1).trans_lt hk_gt
    exact_mod_cast this.le
  have hk_gt_two_div : 2 / β < (k : ℝ) := (le_max_left (2 / β) 1).trans_lt hk_gt
  have hab := counterexampleRect_bounds hk1
  have hR : IsOpenOrthotope (counterexampleRect k) := by
    rw [counterexampleRect_def]
    exact isOpenOrthotope_boxDomain hab
  have hineq := hbound (counterexampleRect k) hR.nonempty hR.isBounded hR.convex k 1 le_rfl hk1
  rw [dirichletVariationalEigenvalue_counterexampleRect_one hk1,
    dirichletVariationalEigenvalue_counterexampleRect_k hk1,
    Nat.cast_one, div_one, div_self two_ne_zero, Real.rpow_one] at hineq
  have hβk : 2 < β * (k : ℝ) := by
    have := mul_lt_mul_of_pos_left hk_gt_two_div hβ_pos
    rwa [mul_div_cancel₀ _ hβ_pos.ne'] at this
  have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hk_sq : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hk1)
  have hfac : (1 : ℝ) < 1 + 1 / (k : ℝ) ^ 2 := lt_add_of_pos_right 1 (by positivity)
  have h1 : 2 * Real.pi ^ 2 < β * (k : ℝ) * Real.pi ^ 2 :=
    mul_lt_mul_of_pos_right hβk hpi_sq
  have h2 : β * (k : ℝ) * Real.pi ^ 2 <
      β * (k : ℝ) * (Real.pi ^ 2 * (1 + 1 / (k : ℝ) ^ 2)) := by
    have hβk_pi : 0 < β * (k : ℝ) * Real.pi ^ 2 := by positivity
    nlinarith
  linarith

end Counterexample

/-! ### Eigenvalue Multiplicity Bound -/

section MultiplicityCorollary

/-- Multiplicity `m_k(Ω)` of the `k`-th variational Dirichlet eigenvalue `λ_k(Ω)`, defined as the
number of indices `j ≥ 1` with `λ_j(Ω) = λ_k(Ω)`. -/
def dirichletEigenvalueMultiplicity {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) : ℕ :=
  {j : ℕ | 1 ≤ j ∧ dirichletVariationalEigenvalue Ω j = dirichletVariationalEigenvalue Ω k}.ncard

/-- Definitional expansion of `dirichletEigenvalueMultiplicity`. -/
theorem dirichletEigenvalueMultiplicity_def {n : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    dirichletEigenvalueMultiplicity Ω k =
      {j : ℕ | 1 ≤ j ∧
        dirichletVariationalEigenvalue Ω j = dirichletVariationalEigenvalue Ω k}.ncard := by
  rfl

/-- **Dirichlet eigenvalue multiplicity upper bound**: for `n ≥ 1`, any nonempty bounded open
convex domain `Ω ⊆ ℝ^n`, and any `k ≥ 1` satisfying `alphaConst n * λ₁(Ω) < λ_k(Ω)`, the
multiplicity `m_k(Ω)` satisfies `m_k(Ω) ≤ 12^{n/2} * n^{3n/2} * j_{n/2 - 1, 1}^n * k`. -/
theorem corollary1_3 {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hbd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {k : ℕ} (hk : 1 ≤ k)
    (hgt : alphaConst n * dirichletVariationalEigenvalue Ω 1 <
      dirichletVariationalEigenvalue Ω k) :
    (dirichletEigenvalueMultiplicity Ω k : ℝ) ≤
      (12 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (3 * (n : ℝ) / 2) *
        Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ n * (k : ℝ) := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  let S : Set ℕ :=
    {j : ℕ | 1 ≤ j ∧ dirichletVariationalEigenvalue Ω j = dirichletVariationalEigenvalue Ω k}
  have hS_fin : S.Finite :=
    (TauCeti.PDE.finite_setOf_dirichletVariationalEigenvalue_le_of_isBounded hbd hne
      (dirichletVariationalEigenvalue Ω k)).subset fun j hj ↦ ⟨hj.1, hj.2.le⟩
  have hS_ne : S.Nonempty := ⟨k, hk, rfl⟩
  have hS_bdd : BddAbove S := hS_fin.bddAbove
  let j_max : ℕ := sSup S
  have hj_mem : j_max ∈ S := Nat.sSup_mem hS_ne hS_bdd
  have hkj : k ≤ j_max := le_csSup hS_bdd ⟨hk, rfl⟩
  have hm_le_j : dirichletEigenvalueMultiplicity Ω k ≤ j_max := by
    rw [dirichletEigenvalueMultiplicity_def]
    have hsub : S ⊆ Set.Icc 1 j_max := fun j hj ↦ ⟨hj.1, le_csSup hS_bdd hj⟩
    have hcard := Set.ncard_le_ncard hsub (Set.finite_Icc 1 j_max)
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc] at hcard
    dsimp only [S] at hcard
    have hj1 : 1 ≤ j_max := hj_mem.1
    omega
  have hlow := theorem1_2_explicit hn hne hbd hconv hk hkj hgt
  rw [hj_mem.2] at hlow
  have hlamk_pos : 0 < dirichletVariationalEigenvalue Ω k :=
    TauCeti.PDE.dirichletVariationalEigenvalue_pos_of_isBounded hbd hne hk
  have hbeta_mul_le :
      betaConst n * ((j_max : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤ 1 :=
    le_of_mul_le_mul_right (by simpa using hlow) hlamk_pos
  have hbeta_pos : 0 < betaConst n := betaConst_pos hn
  have hrpow_le :
      ((j_max : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) ≤ 1 / betaConst n := by
    rw [le_div_iff₀' hbeta_pos]
    exact hbeta_mul_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrpow_lift :=
    Real.rpow_le_rpow (by positivity) hrpow_le (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
  have hlhs_eq :
      (((j_max : ℝ) / (k : ℝ)) ^ ((2 : ℝ) / (n : ℝ))) ^ ((n : ℝ) / 2) =
        (j_max : ℝ) / (k : ℝ) := by
    rw [← Real.rpow_mul (by positivity)]
    have hexp : ((2 : ℝ) / (n : ℝ)) * ((n : ℝ) / 2) = 1 := by field_simp [hn_pos.ne']
    rw [hexp, Real.rpow_one]
  have hinv_beta :
      1 / betaConst n =
        12 * (n : ℝ) ^ 3 * Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2 := by
    rw [betaConst_def, one_div_one_div]
  have hj_pos : 0 < Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 := by
    have : (1 : ℝ) < Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 :=
      one_lt_besselJOrderZero_half_dim_sub_one hn
    linarith
  have hrhs_eq :
      (1 / betaConst n) ^ ((n : ℝ) / 2) =
        (12 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (3 * (n : ℝ) / 2) *
          Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ n := by
    rw [hinv_beta, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity)]
    have hn3 : ((n : ℝ) ^ 3) ^ ((n : ℝ) / 2) = (n : ℝ) ^ (3 * (n : ℝ) / 2) := by
      rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le]
      congr 1
      push_cast
      ring
    have hj_pow :
        (Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ 2) ^ ((n : ℝ) / 2) =
          Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ n := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hj_pos.le]
      have hexp : ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
    rw [hn3, hj_pow]
  rw [hlhs_eq, hrhs_eq] at hrpow_lift
  have hj_le :
      (j_max : ℝ) ≤
        (12 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (3 * (n : ℝ) / 2) *
          Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ n * (k : ℝ) :=
    (div_le_iff₀ hk_pos).mp hrpow_lift
  exact (Nat.cast_le.mpr hm_le_j).trans hj_le

end MultiplicityCorollary

/-! ### Non-Vacuity and Joint-Satisfiability Witnesses -/

section NonVacuityWitnesses

private theorem unitSquareDomain_isOpenOrthotope : IsOpenOrthotope unitSquareDomain := by
  rw [unitSquareDomain_def, ← TauCeti.PDE.boxDomain_eq_openBox]
  exact isOpenOrthotope_boxDomain fun _ ↦ zero_lt_one

/-- Concrete non-vacuity witness for the universal upper eigenvalue ratio bound on
`unitSquareDomain = (0, 1)²` at `l = 1`, `k = 2`. -/
theorem theorem1_1_nonvacuity_unitSquareDomain :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Bornology.IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Convex ℝ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      dirichletVariationalEigenvalue unitSquareDomain 2 ≤
        thm1_1Const 2 * ((2 : ℝ) / (1 : ℝ)) ^ ((2 : ℝ) / 2) *
          dirichletVariationalEigenvalue unitSquareDomain 1 := by
  have hR := unitSquareDomain_isOpenOrthotope
  refine ⟨hR.nonempty, hR.isBounded, hR.convex, ?_⟩
  simpa using theorem1_1_explicit (n := 2) (by omega) hR.nonempty hR.isBounded hR.convex
    (k := 2) (l := 1) (by omega) (by omega)

/-- Joint-satisfiability witness for the universal lower eigenvalue ratio bound on
`unitSquareDomain = (0, 1)²`: there exists an index `l ≥ 1` exceeding the spectral threshold
`alphaConst 2 * λ₁(unitSquareDomain)`, and the lower ratio bound holds for every `k ≥ l`. -/
theorem theorem1_2_nonvacuity_unitSquareDomain :
    ∃ l : ℕ, 1 ≤ l ∧
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Bornology.IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Convex ℝ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      alphaConst 2 * dirichletVariationalEigenvalue unitSquareDomain 1 <
        dirichletVariationalEigenvalue unitSquareDomain l ∧
      ∀ k : ℕ, l ≤ k →
        betaConst 2 * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / 2) *
            dirichletVariationalEigenvalue unitSquareDomain l ≤
          dirichletVariationalEigenvalue unitSquareDomain k := by
  have hR := unitSquareDomain_isOpenOrthotope
  have htend :=
    TauCeti.PDE.tendsto_dirichletVariationalEigenvalue_atTop_of_isBounded hR.isBounded hR.nonempty
  obtain ⟨L, hL⟩ :=
    (tendsto_atTop.mp htend
      (alphaConst 2 * dirichletVariationalEigenvalue unitSquareDomain 1 + 1)).exists_forall_of_atTop
  let l : ℕ := max L 1
  have hl1 : 1 ≤ l := le_max_right L 1
  have hgt :
      alphaConst 2 * dirichletVariationalEigenvalue unitSquareDomain 1 <
        dirichletVariationalEigenvalue unitSquareDomain l :=
    lt_of_lt_of_le (lt_add_one _) (hL l (le_max_left L 1))
  refine ⟨l, hl1, hR.nonempty, hR.isBounded, hR.convex, hgt, fun k hlk ↦ ?_⟩
  simpa using theorem1_2_explicit (n := 2) (by omega) hR.nonempty hR.isBounded hR.convex hl1 hlk
    hgt

/-- Joint-satisfiability witness for the multiplicity upper bound on
`unitSquareDomain = (0, 1)²`: there exists an index `k ≥ 1` satisfying
`alphaConst 2 * λ₁(unitSquareDomain) < λ_k(unitSquareDomain)` together with the multiplicity
upper bound. -/
theorem corollary1_3_nonvacuity_unitSquareDomain :
    ∃ k : ℕ, 1 ≤ k ∧
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      Bornology.IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Convex ℝ (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ∧
      alphaConst 2 * dirichletVariationalEigenvalue unitSquareDomain 1 <
        dirichletVariationalEigenvalue unitSquareDomain k ∧
      (dirichletEigenvalueMultiplicity unitSquareDomain k : ℝ) ≤
        (12 : ℝ) ^ ((2 : ℝ) / 2) * (2 : ℝ) ^ (3 * (2 : ℝ) / 2) *
          Real.besselJOrderZero ((2 : ℝ) / 2 - 1) 1 ^ 2 * (k : ℝ) := by
  obtain ⟨k, hk1, hne, hbd, hconv, hgt, _⟩ := theorem1_2_nonvacuity_unitSquareDomain
  refine ⟨k, hk1, hne, hbd, hconv, hgt, ?_⟩
  simpa using corollary1_3 (n := 2) (by omega) hne hbd hconv hk1 hgt

/-- Dimension-general joint-satisfiability witness: in every dimension `n ≥ 1`, the symmetric
unit cube `(-1, 1)^n` is nonempty, bounded, open, and convex, and has an index `l ≥ 1`
satisfying `alphaConst n * λ₁ < λ_l`, together with both the lower eigenvalue ratio bound for all
`k ≥ l` and the multiplicity upper bound at `l`. -/
theorem theorem1_2_joint_satisfiability {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin n))) (l : ℕ), 1 ≤ l ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty ∧
      Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      alphaConst n * dirichletVariationalEigenvalue Ω 1 <
        dirichletVariationalEigenvalue Ω l ∧
      (∀ k : ℕ, l ≤ k →
        betaConst n * ((k : ℝ) / (l : ℝ)) ^ ((2 : ℝ) / (n : ℝ)) *
            dirichletVariationalEigenvalue Ω l ≤
          dirichletVariationalEigenvalue Ω k) ∧
      (dirichletEigenvalueMultiplicity Ω l : ℝ) ≤
        (12 : ℝ) ^ ((n : ℝ) / 2) * (n : ℝ) ^ (3 * (n : ℝ) / 2) *
          Real.besselJOrderZero ((n : ℝ) / 2 - 1) 1 ^ n * (l : ℝ) := by
  have : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := Convex.orthotopeOpen (fun _ : Fin n ↦ (1 : ℝ))
  have hR : IsOpenOrthotope Ω := isOpenOrthotope_orthotopeOpen fun _ ↦ zero_lt_one
  have htend :=
    TauCeti.PDE.tendsto_dirichletVariationalEigenvalue_atTop_of_isBounded hR.isBounded hR.nonempty
  obtain ⟨L, hL⟩ :=
    (tendsto_atTop.mp htend
      (alphaConst n * dirichletVariationalEigenvalue Ω 1 + 1)).exists_forall_of_atTop
  let l : ℕ := max L 1
  have hl1 : 1 ≤ l := le_max_right L 1
  have hgt :
      alphaConst n * dirichletVariationalEigenvalue Ω 1 <
        dirichletVariationalEigenvalue Ω l :=
    lt_of_lt_of_le (lt_add_one _) (hL l (le_max_left L 1))
  exact ⟨Ω, l, hl1, hR.nonempty, hR.isBounded, hR.convex, hgt,
    fun _ hlk ↦ theorem1_2_explicit hn hR.nonempty hR.isBounded hR.convex hl1 hlk hgt,
    corollary1_3 hn hR.nonempty hR.isBounded hR.convex hl1 hgt⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2604_11114
