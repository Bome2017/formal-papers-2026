module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Yiming Liu, Yilun Tang, "On
   the Real Waring Rank of a Biharmonic Form", arXiv:2610.17565,
   https://arxiv.org/abs/2610.17565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_17565.CycloidRegions

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Interior and Distinct-Parameter Perturbation Lemmas for Cycloidal Regions

Formalizes Lemmas 3.7 and 3.8 (`\label{lemma:interior-er}`, `\label{lemma:interior-hr}`) of
*On the Real Waring Rank of a Biharmonic Form* (`arXiv:2610.17565`,
`documents/section-03.tex`) under standard Lean axioms: for every
non-exceptional parameter in `paramM r \ exceptionalX r` (respectively `paramN r \ exceptionalY r`
with `2 ≤ r`), its image under `epicycloidMap r` (respectively `hypocycloidMap r`) lies in the
topological interior of `regionE r` (respectively `regionH r`) and coincides with the image of a
parameter with pairwise distinct entries.

## Main declarations

- `Papers.«arxiv-2610.17565».epicycloidMap_mem_interior_regionE`,
  `Papers.«arxiv-2610.17565».exists_injective_epicycloidMap_eq`,
  `Papers.«arxiv-2610.17565».regionEDist_subset_interior_regionE`.
- `Papers.«arxiv-2610.17565».hypocycloidMap_mem_interior_regionH`,
  `Papers.«arxiv-2610.17565».exists_injective_hypocycloidMap_eq`,
  `Papers.«arxiv-2610.17565».regionHDist_subset_interior_regionH`.

## Source correspondence

`documents/section-03.tex` (`arXiv:2610.17565`):
- `\label{lemma:interior-er}`: `epicycloidMap_mem_interior_regionE`,
  `exists_injective_epicycloidMap_eq`, `regionEDist_subset_interior_regionE`.
- `\label{lemma:interior-hr}`: `hypocycloidMap_mem_interior_regionH`,
  `exists_injective_hypocycloidMap_eq`, `regionHDist_subset_interior_regionH`.
  Explicit index lower bounds (`2 ≤ r`, `3 ≤ r`) reflect the standing degree assumptions of
  Section 3 (`r = d - 2 ≥ 2`) and the degeneracy of the `r = 2` hypocycloid.
-/

public section

namespace Papers.arxiv_2610_17565

open Filter Function Metric Set
open scoped Topology

/-! ### 1. Exponential, Linear, Geometric, and Local-Inverse Perturbation Helpers -/

private lemma exists_notMem_finset_exp_I (S : Finset ℂ) :
    ∃ t : ℝ, Complex.exp (Complex.I * t) ∉ S := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * t)
  have hinj : InjOn f (Ioo 0 (2 * Real.pi)) := fun x hx y hy hxy ↦
    Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by simp) ⟨hx.1, hx.2.le⟩
      ⟨hy.1, hy.2.le⟩ (Subtype.ext (by simpa [f, Circle.coe_exp, mul_comm] using hxy))
  have hnot : ¬ f '' Ioo 0 (2 * Real.pi) ⊆ (S : Set ℂ) := fun hsub ↦
    ((Set.Ioo_infinite Real.two_pi_pos).image hinj) (S.finite_toSet.subset hsub)
  obtain ⟨_, ⟨t, _, rfl⟩, htS⟩ := not_subset.mp hnot
  exact ⟨t, htS⟩

private lemma exp_I_arg_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * Complex.arg z) = z := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  simpa [c, Circle.coe_exp, mul_comm] using congrArg Subtype.val (Circle.exp_arg c)

private lemma exp_I_mul_ne_one_of_pos_of_lt_two_pi {x : ℝ} (hx0 : 0 < |x|)
    (hxpi : |x| < 2 * Real.pi) : Complex.exp (Complex.I * x) ≠ 1 := by
  intro h
  have hc : Circle.exp x = 1 := Subtype.ext (by simpa [Circle.coe_exp, mul_comm] using h)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hc
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    have : x ≤ -(2 * Real.pi) := by rw [hn]; nlinarith [Real.two_pi_pos]
    linarith [(abs_lt.mp hxpi).1]
  · simp [hn] at hx0
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have : 2 * Real.pi ≤ x := by rw [hn]; nlinarith [Real.two_pi_pos]
    linarith [(abs_lt.mp hxpi).2]

private lemma unit_circle_not_collinear {z₁ z₂ z₃ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (h₃ : ‖z₃‖ = 1) (hcol : (z₂ - z₁).re * (z₃ - z₁).im - (z₂ - z₁).im * (z₃ - z₁).re = 0) :
    z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃ := by
  by_contra! hne
  rcases hne with ⟨h12, h13, h23⟩
  let u : ℂ := z₂ - z₁
  let w : ℂ := z₃ - z₁
  have hnormSq : ∀ z : ℂ, ‖z‖ = 1 → z.re ^ 2 + z.im ^ 2 = 1 := fun z hz ↦ by
    have := congrArg (· ^ 2) hz
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    linarith
  have hur : 0 < u.re ^ 2 + u.im ^ 2 := by
    have h0 : u ≠ 0 := sub_ne_zero.mpr h12.symm
    by_contra hle
    exact h0 (Complex.ext (by rw [Complex.zero_re]; nlinarith [sq_nonneg u.re, sq_nonneg u.im])
      (by rw [Complex.zero_im]; nlinarith [sq_nonneg u.re, sq_nonneg u.im]))
  let r2 : ℝ := u.re ^ 2 + u.im ^ 2
  let t : ℝ := (u.re * w.re + u.im * w.im) / r2
  have hwre : w.re = t * u.re := by
    dsimp only [t, r2]; field_simp [hur.ne']; linear_combination -u.im * hcol
  have hwim : w.im = t * u.im := by
    dsimp only [t, r2]; field_simp [hur.ne']; linear_combination u.re * hcol
  have hn1 := hnormSq z₁ h₁
  have hn2 := hnormSq z₂ h₂
  have hn3 := hnormSq z₃ h₃
  have hquad : (t ^ 2 - t) * r2 = 0 := by
    have hz2 : z₂.re = z₁.re + u.re ∧ z₂.im = z₁.im + u.im := ⟨by simp [u], by simp [u]⟩
    have hz3 : z₃.re = z₁.re + t * u.re ∧ z₃.im = z₁.im + t * u.im :=
      ⟨by simp only [w, Complex.sub_re] at hwre; linarith,
       by simp only [w, Complex.sub_im] at hwim; linarith⟩
    rw [hz2.1, hz2.2] at hn2
    rw [hz3.1, hz3.2] at hn3
    dsimp only [r2]
    linear_combination hn3 - t * hn2 + (t - 1) * hn1
  have ht : t = 0 ∨ t = 1 := by
    have : t * (t - 1) = 0 := by linarith [(mul_eq_zero.mp hquad).resolve_right hur.ne']
    rcases mul_eq_zero.mp this with ht0 | h1
    · exact Or.inl ht0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases ht with ht0 | ht1
  · exact h13 (Complex.ext (by simp only [w, Complex.sub_re, ht0] at hwre; linarith)
      (by simp only [w, Complex.sub_im, ht0] at hwim; linarith)).symm
  · exact h23 (Complex.ext (by simp only [u, w, Complex.sub_re, ht1] at hwre ⊢; linarith)
      (by simp only [u, w, Complex.sub_im, ht1] at hwim ⊢; linarith)).symm

private noncomputable def equiv2D (u w : ℝ × ℝ) (hdet : u.1 * w.2 - u.2 * w.1 ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun y := y.1 • u + y.2 • w
  invFun z :=
    let d := u.1 * w.2 - u.2 * w.1
    ((w.2 * z.1 - w.1 * z.2) / d, (-u.2 * z.1 + u.1 * z.2) / d)
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  left_inv x := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      exact (div_eq_iff hdet).mpr (by ring)
  right_inv z := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] <;>
      exact (div_eq_iff hdet).mpr (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma equiv2D_apply (u w : ℝ × ℝ) (hdet : u.1 * w.2 - u.2 * w.1 ≠ 0) (y : ℝ × ℝ) :
    equiv2D u w hdet y = y.1 • u + y.2 • w := by rfl

private noncomputable def equiv3D (a b c : ℝ × ℝ × ℝ) (ha : a.1 = 1) (hb : b.1 = 1)
    (hc : c.1 = 1)
    (hdet : (b.2.1 - a.2.1) * (c.2.2 - a.2.2) - (b.2.2 - a.2.2) * (c.2.1 - a.2.1) ≠ 0) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := equiv2D (b.2 - a.2) (c.2 - a.2) hdet
  { toFun := fun y ↦ y.1 • a + y.2.1 • b + y.2.2 • c
    invFun := fun z ↦
      let q := e.symm (z.2 - z.1 • a.2)
      (z.1 - q.1 - q.2, q)
    map_add' := fun _ _ ↦ by ext <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext <;> simp <;> ring
    left_inv := fun y ↦ by
      have h2 : (y.1 • a + y.2.1 • b + y.2.2 • c).2 -
          (y.1 • a + y.2.1 • b + y.2.2 • c).1 • a.2 = e (y.2.1, y.2.2) := by
        ext <;> simp [e, ha, hb, hc, equiv2D_apply] <;> ring
      have hq : e.symm ((y.1 • a + y.2.1 • b + y.2.2 • c).2 -
          (y.1 • a + y.2.1 • b + y.2.2 • c).1 • a.2) = (y.2.1, y.2.2) := by
        rw [h2, e.symm_apply_apply]
      dsimp only
      rw [hq]
      ext <;> simp [ha, hb, hc]; ring
    right_inv := fun z ↦ by
      have hq' := e.apply_symm_apply (z.2 - z.1 • a.2)
      change (e.symm (z.2 - z.1 • a.2)).1 • (b.2 - a.2) +
        (e.symm (z.2 - z.1 • a.2)).2 • (c.2 - a.2) = z.2 - z.1 • a.2 at hq'
      have hq1 := congrArg Prod.fst hq'
      have hq2 := congrArg Prod.snd hq'
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul] at hq1 hq2
      ext
      · simp [ha, hb, hc]; ring
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linarith
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma equiv3D_apply (a b c : ℝ × ℝ × ℝ) (ha : a.1 = 1) (hb : b.1 = 1) (hc : c.1 = 1)
    (hdet : (b.2.1 - a.2.1) * (c.2.2 - a.2.2) - (b.2.2 - a.2.2) * (c.2.1 - a.2.1) ≠ 0)
    (y : ℝ × ℝ × ℝ) :
    equiv3D a b c ha hb hc hdet y = y.1 • a + y.2.1 • b + y.2.2 • c := by rfl

private lemma exists_mem_ker_forall_ne {n : ℕ} {E : Type}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (df : (Fin n → ℝ) →L[ℝ] E)
    (P : Finset (Fin n × Fin n))
    (hP : ∀ p ∈ P, ∃ u : Fin n → ℝ, df u = 0 ∧ u p.1 ≠ u p.2) :
    ∃ v : Fin n → ℝ, df v = 0 ∧ ∀ p ∈ P, v p.1 ≠ v p.2 := by
  classical
  induction P using Finset.induction with
  | empty => exact ⟨0, map_zero df, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨v, hv_ker, hv_ne⟩ := ih fun p hp ↦ hP p (Finset.mem_insert_of_mem hp)
    obtain ⟨w, hw_ker, hw_ne⟩ := hP a (Finset.mem_insert_self a S)
    let bad : Finset ℝ := (insert a S).image fun q ↦ -(v q.1 - v q.2) / (w q.1 - w q.2)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨v + t • w, by rw [map_add, map_smul, hv_ker, hw_ker, smul_zero, add_zero],
      fun q hq hEq ↦ ?_⟩
    have hlin : (v q.1 - v q.2) + t * (w q.1 - w q.2) = 0 := by
      have : v q.1 + t * w q.1 = v q.2 + t * w q.2 := by simpa using hEq
      linarith
    by_cases hwq : w q.1 = w q.2
    · have hqa : q ≠ a := fun hqa' ↦ hw_ne (hqa' ▸ hwq)
      exact hv_ne q ((Finset.mem_insert.mp hq).resolve_left hqa)
        (by rw [hwq, sub_self, mul_zero, add_zero, sub_eq_zero] at hlin; exact hlin)
    · have ht_eq : t = -(v q.1 - v q.2) / (w q.1 - w q.2) := by
        field_simp [sub_ne_zero.mpr hwq]; linarith
      exact ht (Finset.mem_image.mpr ⟨q, hq, ht_eq.symm⟩)

private lemma exp_I_mul_sub_eq_one_of_eq {a b : ℝ}
    (h : Complex.exp (Complex.I * a) = Complex.exp (Complex.I * b)) :
    Complex.exp (Complex.I * ↑(a - b)) = 1 := by
  rw [show Complex.I * ↑(a - b) = Complex.I * ↑a - Complex.I * ↑b by push_cast; ring,
    Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]

private lemma exists_nhds_and_injective_perturbation {n : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : (Fin n → ℝ) → E) (df : (Fin n → ℝ) →L[ℝ] E) (θ : Fin n → ℝ)
    (hf : HasStrictFDerivAt f df θ) (g : E →L[ℝ] (Fin n → ℝ)) (L : E ≃L[ℝ] E)
    (hL : df.comp g = (L : E →L[ℝ] E))
    (hker : ∀ j k : Fin n, j ≠ k →
      Complex.exp (Complex.I * θ j) = Complex.exp (Complex.I * θ k) →
      ∃ u : Fin n → ℝ, df u = 0 ∧ u j ≠ u k) :
    (∀ᶠ z in 𝓝 (f θ), ∃ t : Fin n → ℝ, f t = z) ∧
      ∃ t : Fin n → ℝ, f t = f θ ∧ Injective (fun j ↦ Complex.exp (Complex.I * t j)) := by
  classical
  have h1 : ∀ᶠ z in 𝓝 (f θ), ∃ t : Fin n → ℝ, f t = z := by
    have hlin : HasStrictFDerivAt (fun y : E ↦ θ + g y) g 0 := by
      simpa using (hasStrictFDerivAt_const θ (0 : E)).add (g.hasStrictFDerivAt (x := 0))
    have hg0 : θ + g 0 = θ := by simp
    have hψ : HasStrictFDerivAt (fun y : E ↦ f (θ + g y)) (L : E →L[ℝ] E) 0 :=
      ((hg0.symm ▸ hf).comp (0 : E) hlin).congr_fderiv hL
    have hrinv := hψ.eventually_right_inverse
    simp only [map_zero, add_zero] at hrinv
    exact hrinv.mono fun _ hz ↦ ⟨_, hz⟩
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦
    p.1 ≠ p.2 ∧ Complex.exp (Complex.I * θ p.1) = Complex.exp (Complex.I * θ p.2)
  obtain ⟨v, hv_ker, hv_ne⟩ := exists_mem_ker_forall_ne df P fun p hp ↦ by
    rw [Finset.mem_filter] at hp; exact hker p.1 p.2 hp.2.1 hp.2.2
  let aff : ℝ × E → Fin n → ℝ := fun p ↦ θ + p.1 • v + g p.2
  let aff0 : (ℝ × E) →L[ℝ] (Fin n → ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).comp (ContinuousLinearMap.fst ℝ ℝ E) +
      g.comp (ContinuousLinearMap.snd ℝ ℝ E)
  have haff_eq : aff = fun p ↦ θ + aff0 p := by
    ext p j; simp [aff, aff0, add_assoc]
  have hf_comp : HasStrictFDerivAt (fun p : ℝ × E ↦ f (aff p)) (df.comp aff0) (0, 0) := by
    have haff_d : HasStrictFDerivAt aff aff0 (0, 0) := by
      rw [haff_eq]
      simpa using (hasStrictFDerivAt_const θ ((0 : ℝ), (0 : E))).add
        (aff0.hasStrictFDerivAt (x := (0, 0)))
    have h0 : aff (0, 0) = θ := by simp [aff]
    exact (h0.symm ▸ hf).comp (0, 0) haff_d
  let Lprod : (ℝ × E) ≃L[ℝ] (ℝ × E) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L
  let Φ : ℝ × E → ℝ × E := fun p ↦ (p.1, f (aff p))
  have hcomp_eq : df.comp aff0 = (L : E →L[ℝ] E).comp (ContinuousLinearMap.snd ℝ ℝ E) := by
    apply ContinuousLinearMap.ext; rintro ⟨ds, dy⟩
    simp only [ContinuousLinearMap.comp_apply]
    have haff0 : aff0 (ds, dy) = ds • v + g dy := by simp [aff0]
    rw [haff0, map_add, map_smul, hv_ker, smul_zero, zero_add, ← ContinuousLinearMap.comp_apply,
      hL]
    rfl
  have hΦ : HasStrictFDerivAt Φ (Lprod : (ℝ × E) →L[ℝ] (ℝ × E)) (0, 0) := by
    have hprod := (ContinuousLinearMap.fst ℝ ℝ E).hasStrictFDerivAt.prodMk hf_comp
    refine hprod.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨ds, dy⟩
    simp [Lprod, hcomp_eq]
  let invΦ := hΦ.localInverse Φ Lprod (0, 0)
  let γ : ℝ → ℝ × E := fun s ↦ invΦ (s, f θ)
  let y : ℝ → E := fun s ↦ (γ s).2
  let δ : ℝ → Fin n → ℝ := fun s ↦ θ + s • v + g (y s)
  have hΦ0 : Φ (0, 0) = (0, f θ) := by simp [Φ, aff]
  have hγ0 : γ 0 = (0, 0) := by
    dsimp only [γ]; rw [← hΦ0]; exact hΦ.localInverse_apply_image
  have hy0 : y 0 = 0 := by simp [y, hγ0]
  have hrinv_δ : ∀ᶠ s in 𝓝 (0 : ℝ), f (δ s) = f θ := by
    have hcont : Tendsto (fun s : ℝ ↦ (s, f θ)) (𝓝 0) (𝓝 (Φ (0, 0))) := by
      rw [hΦ0]; exact (continuous_id.prodMk continuous_const).tendsto 0
    refine (hcont.eventually hΦ.eventually_right_inverse).mono fun s hs ↦ ?_
    have hs1 : (γ s).1 = s := congrArg Prod.fst hs
    have hs2 : f (aff (γ s)) = f θ := congrArg Prod.snd hs
    simpa [δ, aff, y, hs1] using hs2
  have hy_deriv : HasDerivAt y 0 0 := by
    have hinv_d : HasStrictFDerivAt invΦ (Lprod.symm : (ℝ × E) →L[ℝ] (ℝ × E)) (0, f θ) := by
      simpa [invΦ, hΦ0] using hΦ.to_localInverse
    have hline : HasStrictFDerivAt (fun s : ℝ ↦ (s, f θ)) (ContinuousLinearMap.inl ℝ ℝ E) 0 := by
      have hinl : ContinuousLinearMap.inl ℝ ℝ E = (ContinuousLinearMap.id ℝ ℝ).prod 0 := by
        apply ContinuousLinearMap.ext; intro s; rfl
      rw [hinl]
      exact (hasStrictFDerivAt_id (0 : ℝ)).prodMk (hasStrictFDerivAt_const (f θ) (0 : ℝ))
    have hy_d := (ContinuousLinearMap.snd ℝ ℝ E).hasStrictFDerivAt.comp 0 (hinv_d.comp 0 hline)
    have hzero : (ContinuousLinearMap.snd ℝ ℝ E).comp
        ((Lprod.symm : (ℝ × E) →L[ℝ] (ℝ × E)).comp (ContinuousLinearMap.inl ℝ ℝ E)) = 0 := by
      apply ContinuousLinearMap.ext; intro x; simp [Lprod]
    rw [hzero] at hy_d
    simpa using hy_d.hasFDerivAt.hasDerivAt
  have hg_slope : Tendsto (fun s : ℝ ↦ g (s⁻¹ • y s)) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ ↦ s⁻¹ • y s) (𝓝[≠] 0) (𝓝 0) := by
      have hsl := hasDerivAt_iff_tendsto_slope.mp hy_deriv
      refine hsl.congr fun s ↦ ?_
      simp [slope_def_module, hy0]
    have hg0 : g 0 = 0 := map_zero g
    exact (hg0 ▸ g.continuous.tendsto 0).comp ht
  have hδ_cont : ContinuousAt δ 0 :=
    (continuous_const.continuousAt.add (continuousAt_id.smul continuousAt_const)).add
      (g.continuous.continuousAt.comp hy_deriv.continuousAt)
  have hδ0 : δ 0 = θ := by simp [δ, hy0]
  have hpair : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Complex.exp (Complex.I * δ s p.1) ≠ Complex.exp (Complex.I * δ s p.2) := by
    intro ⟨j, k⟩ hjk
    by_cases heq : Complex.exp (Complex.I * θ j) = Complex.exp (Complex.I * θ k)
    · have hvk : v j ≠ v k := hv_ne (j, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, heq⟩)
      have hv_pos : 0 < |v j - v k| := abs_pos.mpr (sub_ne_zero.mpr hvk)
      have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          |g (s⁻¹ • y s) j - g (s⁻¹ • y s) k| < |v j - v k| / 2 := by
        have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx
        have ht : Tendsto (fun s : ℝ ↦ g (s⁻¹ • y s) j - g (s⁻¹ • y s) k) (𝓝[>] 0) (𝓝 0) := by
          simpa only [Function.comp_def, Pi.zero_apply, sub_zero] using
            (((continuous_apply j).tendsto 0).sub ((continuous_apply k).tendsto 0)).comp
              (hg_slope.mono_left hsub)
        exact (ht.eventually (Metric.ball_mem_nhds 0 (half_pos hv_pos))).mono fun _ hx ↦ by
          simpa [Real.dist_eq] using hx
      have hlt2pi : ∀ᶠ s in 𝓝[>] (0 : ℝ), |(δ s j - δ s k) - (θ j - θ k)| < 2 * Real.pi := by
        have hcont_d : ContinuousAt (fun s ↦ (δ s j - δ s k) - (θ j - θ k)) 0 :=
          (((continuous_apply j).continuousAt.comp hδ_cont).sub
            ((continuous_apply k).continuousAt.comp hδ_cont)).sub continuousAt_const
        have hval0 : (δ 0 j - δ 0 k) - (θ j - θ k) = 0 := by simp [hδ0]
        have ht0 := hcont_d.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rw [hval0] at ht0
        exact (ht0.eventually (Metric.ball_mem_nhds 0 Real.two_pi_pos)).mono fun _ hx ↦ by
          simpa [Real.dist_eq] using hx
      filter_upwards [self_mem_nhdsWithin, hsmall, hlt2pi] with s hspos hsm hpi hsame
      have hΔ : (δ s j - δ s k) - (θ j - θ k) =
          s * ((v j - v k) + (g (s⁻¹ • y s) j - g (s⁻¹ • y s) k)) := by
        have hgs : g (y s) = s • g (s⁻¹ • y s) := by rw [← map_smul, smul_inv_smul₀ hspos.ne']
        simp only [δ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgs]; ring
      have hbr : |v j - v k| / 2 < |(v j - v k) + (g (s⁻¹ • y s) j - g (s⁻¹ • y s) k)| := by
        have htri := abs_sub_abs_le_abs_sub (v j - v k) (-(g (s⁻¹ • y s) j - g (s⁻¹ • y s) k))
        rw [sub_neg_eq_add, abs_neg] at htri; linarith
      have hpos_Δ : 0 < |(δ s j - δ s k) - (θ j - θ k)| := by
        rw [hΔ, abs_mul, abs_of_pos hspos]
        exact mul_pos hspos (lt_trans (half_pos hv_pos) hbr)
      refine exp_I_mul_ne_one_of_pos_of_lt_two_pi hpos_Δ hpi ?_
      rw [show Complex.I * ↑((δ s j - δ s k) - (θ j - θ k)) =
        Complex.I * ↑(δ s j - δ s k) - Complex.I * ↑(θ j - θ k) by push_cast; ring,
        Complex.exp_sub, exp_I_mul_sub_eq_one_of_eq hsame, exp_I_mul_sub_eq_one_of_eq heq, div_one]
    · have hcont_e : ContinuousAt
          (fun s ↦ Complex.exp (Complex.I * δ s j) - Complex.exp (Complex.I * δ s k)) 0 :=
        (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
          (Complex.continuous_ofReal.continuousAt.comp
            ((continuous_apply j).continuousAt.comp hδ_cont)))).sub
          (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul
            (Complex.continuous_ofReal.continuousAt.comp
              ((continuous_apply k).continuousAt.comp hδ_cont))))
      have hne0 : Complex.exp (Complex.I * δ 0 j) - Complex.exp (Complex.I * δ 0 k) ≠ 0 := by
        rw [hδ0]; exact sub_ne_zero.mpr heq
      exact ((hcont_e.eventually_ne hne0).filter_mono nhdsWithin_le_nhds).mono fun s hs hsame ↦
        hs (sub_eq_zero.mpr hsame)
  have hall_pairs : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p : Fin n × Fin n, p.1 ≠ p.2 →
      Complex.exp (Complex.I * δ s p.1) ≠ Complex.exp (Complex.I * δ s p.2) :=
    Filter.eventually_all.mpr fun p ↦ if hp : p.1 ≠ p.2 then (hpair p hp).mono fun _ hs _ ↦ hs
      else Filter.Eventually.of_forall fun _ h ↦ (hp h).elim
  obtain ⟨s, hs_eq, hs_inj⟩ := ((hrinv_δ.filter_mono nhdsWithin_le_nhds).and hall_pairs).exists
  exact ⟨h1, δ s, hs_eq, fun j k hjk ↦ by by_contra hne; exact hs_inj (j, k) hne hjk⟩

/-! ### 5. Interior and Distinctness Lemma for Epicycloidal Regions -/

private noncomputable def epicycloidLift {r : ℕ} (t : Fin (r + 1) → ℝ) : Fin (r + 1) → ℂ :=
  fun j ↦ Complex.exp (Complex.I * t j)

private noncomputable def epicycloidU {r : ℕ} (t : Fin (r + 1) → ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (epicycloidMap r (epicycloidLift t))

private noncomputable def epicycloidDU {r : ℕ} (t : Fin (r + 1) → ℝ) :
    (Fin (r + 1) → ℝ) →L[ℝ] (ℝ × ℝ) :=
  let φ : Fin (r + 1) → (Fin (r + 1) → ℝ) →L[ℝ] ℂ := fun j ↦
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))
  let df : (Fin (r + 1) → ℝ) →L[ℝ] ℂ :=
    (∑ j : Fin (r + 1), Complex.exp (Complex.I * t j) • φ j) -
      Complex.exp (Complex.I * ∑ j : Fin (r + 1), t j) • ∑ j : Fin (r + 1), φ j
  Complex.equivRealProdCLM.toContinuousLinearMap.comp df

private lemma hasStrictFDerivAt_epicycloidU {r : ℕ} (t : Fin (r + 1) → ℝ) :
    HasStrictFDerivAt (epicycloidU (r := r)) (epicycloidDU t) t := by
  let φ : Fin (r + 1) → (Fin (r + 1) → ℝ) →L[ℝ] ℂ := fun j ↦
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))
  have hsum : HasStrictFDerivAt (fun u : Fin (r + 1) → ℝ ↦ ∑ j : Fin (r + 1),
      Complex.exp (Complex.I * u j))
      (∑ j : Fin (r + 1), Complex.exp (Complex.I * t j) • φ j) t :=
    HasStrictFDerivAt.fun_sum fun j _ ↦ by
      simpa [φ] using ((φ j).hasStrictFDerivAt (x := t)).cexp
  have hprod_arg : HasStrictFDerivAt
      (fun u : Fin (r + 1) → ℝ ↦ Complex.I * ∑ j : Fin (r + 1), (u j : ℂ))
      (∑ j : Fin (r + 1), φ j) t := by
    have hfun : (fun u : Fin (r + 1) → ℝ ↦ Complex.I * ∑ j : Fin (r + 1), (u j : ℂ)) =
        ⇑(∑ j : Fin (r + 1), φ j) := by
      ext u; simp [φ, Finset.mul_sum]
    rw [hfun]; exact (∑ j : Fin (r + 1), φ j).hasStrictFDerivAt
  have hprod : HasStrictFDerivAt
      (fun u : Fin (r + 1) → ℝ ↦ Complex.exp (Complex.I * ∑ j : Fin (r + 1), u j))
      (Complex.exp (Complex.I * ∑ j : Fin (r + 1), t j) • ∑ j : Fin (r + 1), φ j) t := by
    simpa [Finset.mul_sum] using hprod_arg.cexp
  have hF : HasStrictFDerivAt (fun u : Fin (r + 1) → ℝ ↦ epicycloidMap r (epicycloidLift u))
      ((∑ j : Fin (r + 1), Complex.exp (Complex.I * t j) • φ j) -
        Complex.exp (Complex.I * ∑ j : Fin (r + 1), t j) • ∑ j : Fin (r + 1), φ j) t := by
    convert hsum.sub hprod using 1
    ext u; simp [epicycloidMap_apply, epicycloidLift, ← Complex.exp_sum, Finset.mul_sum]
  exact Complex.equivRealProdCLM.toContinuousLinearMap.hasStrictFDerivAt.comp t hF

private lemma epicycloidDU_single {r : ℕ} (t : Fin (r + 1) → ℝ) (k : Fin (r + 1)) :
    epicycloidDU t (Pi.single k 1) =
      Complex.equivRealProdCLM (Complex.I * (Complex.exp (Complex.I * t k) -
        Complex.exp (Complex.I * ∑ j : Fin (r + 1), t j))) := by
  simp only [epicycloidDU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
  apply congrArg Complex.equivRealProdCLM
  let e : Fin (r + 1) → ℝ := Pi.single k 1
  have hs1 : ∑ j : Fin (r + 1), Complex.exp (Complex.I * t j) •
      (Complex.I • (e j : ℂ)) =
      Complex.exp (Complex.I * t k) * Complex.I := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [e, Pi.single_eq_of_ne hjk]) (by simp)]
    simp [e]
  have hs2 : ∑ j : Fin (r + 1), (Complex.I • (e j : ℂ)) = Complex.I := by
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [e, Pi.single_eq_of_ne hjk]) (by simp)]
    simp [e]
  rw [hs1, hs2]; ring

private lemma epicycloid_rank2_properties {r : ℕ} (θ : Fin (r + 1) → ℝ) {a b : Fin (r + 1)}
    (hdet : (Complex.exp (Complex.I * θ a) - Complex.exp (Complex.I * ∑ j, θ j)).re *
        (Complex.exp (Complex.I * θ b) - Complex.exp (Complex.I * ∑ j, θ j)).im -
      (Complex.exp (Complex.I * θ a) - Complex.exp (Complex.I * ∑ j, θ j)).im *
        (Complex.exp (Complex.I * θ b) - Complex.exp (Complex.I * ∑ j, θ j)).re ≠ 0) :
    epicycloidMap r (epicycloidLift θ) ∈ interior (regionE r) ∧
      ∃ ω' ∈ paramM r, Injective ω' ∧
        epicycloidMap r ω' = epicycloidMap r (epicycloidLift θ) := by
  let u := epicycloidDU θ (Pi.single a 1)
  let w := epicycloidDU θ (Pi.single b 1)
  have hdet_uw : u.1 * w.2 - u.2 * w.1 ≠ 0 := by
    rw [show u = Complex.equivRealProdCLM (Complex.I * (Complex.exp (Complex.I * θ a) -
        Complex.exp (Complex.I * ∑ j, θ j))) from epicycloidDU_single θ a,
      show w = Complex.equivRealProdCLM (Complex.I * (Complex.exp (Complex.I * θ b) -
        Complex.exp (Complex.I * ∑ j, θ j))) from epicycloidDU_single θ b]
    simp only [Complex.equivRealProdCLM_apply, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_sub]
    intro h0; apply hdet; linear_combination h0
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := equiv2D u w hdet_uw
  let g : (ℝ × ℝ) →L[ℝ] (Fin (r + 1) → ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single a 1)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single b 1)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : (epicycloidDU θ).comp g = (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext; rintro ⟨y₁, y₂⟩
    simp [g, L, equiv2D_apply, u, w]
  have hker : ∀ j k : Fin (r + 1), j ≠ k →
      Complex.exp (Complex.I * θ j) = Complex.exp (Complex.I * θ k) →
      ∃ v : Fin (r + 1) → ℝ, epicycloidDU θ v = 0 ∧ v j ≠ v k := fun j k hjk heq ↦
    ⟨Pi.single j 1 - Pi.single k 1,
      by rw [map_sub, epicycloidDU_single, epicycloidDU_single, heq, sub_self],
      by simp [hjk, hjk.symm]; norm_num⟩
  obtain ⟨hnhds, t, ht_eq, ht_inj⟩ := exists_nhds_and_injective_perturbation
    (epicycloidU (r := r)) (epicycloidDU θ) θ (hasStrictFDerivAt_epicycloidU θ) g L hL hker
  refine ⟨?_, epicycloidLift t, mem_paramM_iff.mpr fun j ↦ Complex.norm_exp_I_mul_ofReal (t j),
    ht_inj, Complex.equivRealProdCLM.injective (by simpa [epicycloidU] using ht_eq)⟩
  rw [mem_interior_iff_mem_nhds]
  have hev : ∀ᶠ T in 𝓝 (epicycloidMap r (epicycloidLift θ)),
      ∃ t' : Fin (r + 1) → ℝ, epicycloidU t' = Complex.equivRealProdCLM T :=
    Complex.equivRealProdCLM.continuous.continuousAt.tendsto.eventually hnhds
  exact hev.mono fun T ⟨t', ht'⟩ ↦ mem_regionE_iff.mpr
    ⟨epicycloidLift t', fun j ↦ Complex.norm_exp_I_mul_ofReal (t' j),
      Complex.equivRealProdCLM.injective (by simpa [epicycloidU] using ht')⟩

private lemma epicycloid_theta_reduction {r : ℕ} {ω : Fin (r + 1) → ℂ}
    (hω : ω ∈ paramM r \ exceptionalX r) :
    ∃ θ : Fin (r + 1) → ℝ,
      epicycloidMap r (epicycloidLift θ) = epicycloidMap r ω ∧
      ∃ a b : Fin (r + 1),
        (Complex.exp (Complex.I * θ a) - Complex.exp (Complex.I * ∑ j, θ j)).re *
          (Complex.exp (Complex.I * θ b) - Complex.exp (Complex.I * ∑ j, θ j)).im -
        (Complex.exp (Complex.I * θ a) - Complex.exp (Complex.I * ∑ j, θ j)).im *
          (Complex.exp (Complex.I * θ b) - Complex.exp (Complex.I * ∑ j, θ j)).re ≠ 0 := by
  have hM : ∀ j, ‖ω j‖ = 1 := mem_paramM_iff.mp hω.1
  have hnotX : ω ∉ exceptionalX r := hω.2
  let θ₀ : Fin (r + 1) → ℝ := fun j ↦ Complex.arg (ω j)
  have hlift₀ : epicycloidLift θ₀ = ω := funext fun j ↦ exp_I_arg_eq_of_norm_eq_one (hM j)
  let A : ℂ := Complex.exp (Complex.I * ∑ j, θ₀ j)
  have hA_norm : ‖A‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hA0 : A ≠ 0 := norm_ne_zero_iff.mp (by simp [hA_norm])
  have hA_prod : A = ∏ j, ω j := by
    dsimp only [A]; push_cast
    simp only [Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun j _ ↦ exp_I_arg_eq_of_norm_eq_one (hM j)
  by_cases hrank2 : ∃ a b : Fin (r + 1),
      (ω a - A).re * (ω b - A).im - (ω a - A).im * (ω b - A).re ≠ 0
  · obtain ⟨a, b, hab⟩ := hrank2
    have hLiftA : ∀ k, Complex.exp (Complex.I * θ₀ k) = ω k := fun k ↦ congr_fun hlift₀ k
    exact ⟨θ₀, by rw [hlift₀], a, b, by simp only [hLiftA]; exact hab⟩
  · push Not at hrank2
    obtain ⟨j₀, hj₀⟩ := not_forall.mp fun hall ↦
      hnotX (mem_exceptionalX_iff.mpr ⟨hM, Or.inl ⟨A, hA_norm, hall⟩⟩)
    let B : ℂ := ω j₀
    have hAB : A ≠ B := fun h ↦ hj₀ h.symm
    have htwo : ∀ j : Fin (r + 1), ω j = A ∨ ω j = B := fun j ↦ by
      rcases unit_circle_not_collinear hA_norm (hM j₀) (hM j) (hrank2 j₀ j) with h1 | h2 | h3
      · exact (hAB h1).elim
      · exact Or.inl h2.symm
      · exact Or.inr h3.symm
    let SA : Finset (Fin (r + 1)) := Finset.univ.filter fun j ↦ ω j = A
    have hSA_ge1 : 1 ≤ SA.card := by
      by_contra hlt
      have h0 : SA.card = 0 := by omega
      have h0' : ∀ j, ω j ≠ A := fun j ↦ by
        simpa [SA] using Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp h0) j
      exact hnotX (mem_exceptionalX_iff.mpr
        ⟨hM, Or.inl ⟨B, hM j₀, fun j ↦ (htwo j).resolve_left (h0' j)⟩⟩)
    have hSA_ne1 : SA.card ≠ 1 := by
      intro hcard1
      obtain ⟨j₁, hj₁_eq⟩ := Finset.card_eq_one.mp hcard1
      have hj₁_mem : j₁ ∈ SA := by rw [hj₁_eq]; exact Finset.mem_singleton_self j₁
      have hj₁_A : ω j₁ = A := (Finset.mem_filter.mp hj₁_mem).2
      have hrestB : ∀ j ≠ j₁, ω j = B := fun j hj ↦ (htwo j).resolve_left fun hA ↦ by
        have hmem : j ∈ SA := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA⟩
        rw [hj₁_eq, Finset.mem_singleton] at hmem
        exact hj hmem
      have hprod_B : ∏ j ∈ Finset.univ.erase j₁, ω j = B ^ r := by
        rw [Finset.prod_congr rfl fun j hj ↦ hrestB j (Finset.ne_of_mem_erase hj),
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]
      have hA_eq : A = A * B ^ r := by
        calc A = ∏ j, ω j := hA_prod
          _ = ω j₁ * ∏ j ∈ Finset.univ.erase j₁, ω j :=
                (Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)).symm
          _ = A * B ^ r := by rw [hj₁_A, hprod_B]
      have hBr : B ^ r = 1 := mul_left_cancel₀ hA0 (by simpa using hA_eq.symm)
      exact hnotX (mem_exceptionalX_iff.mpr
        ⟨hM, Or.inr ⟨A, B, j₁, hA_norm, hM j₀, hBr, hj₁_A, hrestB⟩⟩)
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < SA.card)
    have hωj₁ : ω j₁ = A := (Finset.mem_filter.mp hj₁).2
    have hωj₂ : ω j₂ = A := (Finset.mem_filter.mp hj₂).2
    have hprod_erase : ∏ j ∈ Finset.univ.erase j₁, ω j = 1 := by
      have hA_eq : A = A * ∏ j ∈ Finset.univ.erase j₁, ω j := by
        calc A = ∏ j, ω j := hA_prod
          _ = ω j₁ * ∏ j ∈ Finset.univ.erase j₁, ω j :=
                (Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)).symm
          _ = A * ∏ j ∈ Finset.univ.erase j₁, ω j := by rw [hωj₁]
      exact mul_left_cancel₀ hA0 (by simpa using hA_eq.symm)
    obtain ⟨ϑ₁, hϑ₁_not⟩ := exists_notMem_finset_exp_I ({A, B} : Finset ℂ)
    let C : ℂ := Complex.exp (Complex.I * ϑ₁)
    have hCA : C ≠ A := fun h ↦ hϑ₁_not (by simp [C, h])
    have hCB : C ≠ B := fun h ↦ hϑ₁_not (by simp [C, h])
    let θ' : Fin (r + 1) → ℝ := Function.update θ₀ j₁ ϑ₁
    have hlift'_j₁ : epicycloidLift θ' j₁ = C := by simp [epicycloidLift, θ', C]
    have hlift'_ne : ∀ j ≠ j₁, epicycloidLift θ' j = ω j := fun j hj ↦ by
      simp only [epicycloidLift, θ', Function.update_of_ne hj]
      exact exp_I_arg_eq_of_norm_eq_one (hM j)
    have hj₀₁ : j₀ ≠ j₁ := fun h ↦ hAB (hωj₁.symm.trans (h ▸ rfl))
    have hprod'_erase : ∏ j ∈ Finset.univ.erase j₁, epicycloidLift θ' j = 1 := by
      rw [← hprod_erase]
      exact Finset.prod_congr rfl fun j hj ↦ hlift'_ne j (Finset.ne_of_mem_erase hj)
    have hsum'_erase : ∑ j ∈ Finset.univ.erase j₁, epicycloidLift θ' j =
        ∑ j ∈ Finset.univ.erase j₁, ω j :=
      Finset.sum_congr rfl fun j hj ↦ hlift'_ne j (Finset.ne_of_mem_erase hj)
    have hA'_eq : Complex.exp (Complex.I * ∑ j, θ' j) = C := by
      have hprod' : Complex.exp (Complex.I * ∑ j, θ' j) = ∏ j, epicycloidLift θ' j := by
        push_cast; simp only [epicycloidLift, Finset.mul_sum, Complex.exp_sum]
      rw [hprod', ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁), hlift'_j₁, hprod'_erase,
        mul_one]
    have hmap_eq : epicycloidMap r (epicycloidLift θ') = epicycloidMap r ω := by
      rw [epicycloidMap_apply, epicycloidMap_apply,
        ← Finset.add_sum_erase _ (epicycloidLift θ') (Finset.mem_univ j₁),
        ← Finset.add_sum_erase _ ω (Finset.mem_univ j₁),
        ← Finset.mul_prod_erase _ (epicycloidLift θ') (Finset.mem_univ j₁),
        ← Finset.mul_prod_erase _ ω (Finset.mem_univ j₁),
        hlift'_j₁, hsum'_erase, hprod'_erase, hprod_erase, hωj₁, mul_one, mul_one]; ring
    refine ⟨θ', hmap_eq, j₂, j₀, ?_⟩
    change (epicycloidLift θ' j₂ - Complex.exp (Complex.I * ∑ j, θ' j)).re *
        (epicycloidLift θ' j₀ - Complex.exp (Complex.I * ∑ j, θ' j)).im -
      (epicycloidLift θ' j₂ - Complex.exp (Complex.I * ∑ j, θ' j)).im *
        (epicycloidLift θ' j₀ - Complex.exp (Complex.I * ∑ j, θ' j)).re ≠ 0
    rw [hA'_eq, hlift'_ne j₂ hj₁₂.symm, hlift'_ne j₀ hj₀₁, hωj₂]
    intro hcol
    rcases unit_circle_not_collinear (Complex.norm_exp_I_mul_ofReal ϑ₁) hA_norm (hM j₀) hcol with
      h1 | h2 | h3
    · exact hCA h1
    · exact hCB h2
    · exact hAB h3

/-- For `ω ∈ paramM r \ exceptionalX r`, the image `epicycloidMap r ω` is an interior point
of `regionE r`. -/
theorem epicycloidMap_mem_interior_regionE {r : ℕ} {ω : Fin (r + 1) → ℂ}
    (hω : ω ∈ paramM r \ exceptionalX r) :
    epicycloidMap r ω ∈ interior (regionE r) := by
  obtain ⟨θ, hmap, _, _, hdet⟩ := epicycloid_theta_reduction hω
  rw [← hmap]; exact (epicycloid_rank2_properties θ hdet).1

/-- For `ω ∈ paramM r \ exceptionalX r`, there exists an injective parameter `ω' ∈ paramM r`
with `epicycloidMap r ω' = epicycloidMap r ω`. -/
theorem exists_injective_epicycloidMap_eq {r : ℕ} {ω : Fin (r + 1) → ℂ}
    (hω : ω ∈ paramM r \ exceptionalX r) :
    ∃ ω' ∈ paramM r, Injective ω' ∧ epicycloidMap r ω' = epicycloidMap r ω := by
  obtain ⟨θ, hmap, _, _, hdet⟩ := epicycloid_theta_reduction hω
  obtain ⟨ω', hω'M, hω'inj, hω'eq⟩ := (epicycloid_rank2_properties θ hdet).2
  exact ⟨ω', hω'M, hω'inj, hω'eq.trans hmap⟩

/-- For `2 ≤ r`, the distinct-parameter region `regionEDist r` lies in the interior of
`regionE r`. -/
theorem regionEDist_subset_interior_regionE {r : ℕ} (hr : 2 ≤ r) :
    regionEDist r ⊆ interior (regionE r) := by
  intro T hT
  rw [mem_regionEDist_iff] at hT
  obtain ⟨ω, ⟨hωM, hinj⟩, rfl⟩ := hT
  rw [← epicycloidMap_apply r ω]
  refine epicycloidMap_mem_interior_regionE ⟨mem_paramM_iff.mpr hωM, fun hX ↦ ?_⟩
  rw [mem_exceptionalX_iff] at hX
  rcases hX with ⟨_, ⟨p, _, hconst⟩ | ⟨p, q, j₀, _, _, _, _, hrest⟩⟩
  · exact (by simp [Fin.ext_iff]; omega : (0 : Fin (r + 1)) ≠ 1)
      (hinj ((hconst 0).trans (hconst 1).symm))
  · have hcard : 2 ≤ (Finset.univ.erase j₀ : Finset (Fin (r + 1))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase j₀).card)
    exact hj₁₂ (hinj ((hrest j₁ (Finset.ne_of_mem_erase hj₁)).trans
      (hrest j₂ (Finset.ne_of_mem_erase hj₂)).symm))

/-! ### 6. Interior and Distinctness Lemma for Hypocycloidal Regions -/

private noncomputable def hypocycloidLift {r : ℕ} (t : Fin r → ℝ) : Fin r → ℂ :=
  fun j ↦ Complex.exp (Complex.I * t j)

private noncomputable def hypocycloidV {r : ℕ} (t : Fin r → ℝ) : ℝ × ℝ × ℝ :=
  (∑ j : Fin r, t j, ∑ j : Fin r, Real.cos (t j), ∑ j : Fin r, Real.sin (t j))

private lemma hypocycloidV_snd_eq {r : ℕ} (t : Fin r → ℝ) :
    (hypocycloidV t).2 = Complex.equivRealProdCLM (hypocycloidMap r (hypocycloidLift t)) := by
  simp only [hypocycloidV, hypocycloidMap_apply, hypocycloidLift, Complex.equivRealProdCLM_apply,
    Complex.re_sum, Complex.im_sum]
  ext
  · dsimp only
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  · dsimp only
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring

private noncomputable def hypocycloidDV {r : ℕ} (t : Fin r → ℝ) :
    (Fin r → ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (∑ j : Fin r, ContinuousLinearMap.proj j).prod
    ((∑ j : Fin r, (-Real.sin (t j)) • ContinuousLinearMap.proj j).prod
      (∑ j : Fin r, Real.cos (t j) • ContinuousLinearMap.proj j))

private lemma hasStrictFDerivAt_hypocycloidV {r : ℕ} (t : Fin r → ℝ) :
    HasStrictFDerivAt (hypocycloidV (r := r)) (hypocycloidDV t) t := by
  have h1 : HasStrictFDerivAt (fun u : Fin r → ℝ ↦ ∑ j : Fin r, u j)
      (∑ j : Fin r, ContinuousLinearMap.proj j) t :=
    HasStrictFDerivAt.fun_sum fun j _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun u : Fin r → ℝ ↦ ∑ j : Fin r, Real.cos (u j))
      (∑ j : Fin r, (-Real.sin (t j)) • ContinuousLinearMap.proj j) t :=
    HasStrictFDerivAt.fun_sum fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).hasStrictFDerivAt).cos
  have h3 : HasStrictFDerivAt (fun u : Fin r → ℝ ↦ ∑ j : Fin r, Real.sin (u j))
      (∑ j : Fin r, Real.cos (t j) • ContinuousLinearMap.proj j) t :=
    HasStrictFDerivAt.fun_sum fun j _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).hasStrictFDerivAt).sin
  exact h1.prodMk (h2.prodMk h3)

private lemma hypocycloidDV_single {r : ℕ} (t : Fin r → ℝ) (k : Fin r) :
    hypocycloidDV t (Pi.single k 1) = (1, -Real.sin (t k), Real.cos (t k)) := by
  simp only [hypocycloidDV, ContinuousLinearMap.prod_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk]) (by simp),
      Pi.single_eq_same]
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk]) (by simp),
      Pi.single_eq_same, mul_one]
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk]) (by simp),
      Pi.single_eq_same, mul_one]

private lemma hypocycloid_rank3_properties {r : ℕ} {ω : Fin r → ℂ} (hω : ω ∈ paramN r)
    {a b c : Fin r} (hab : ω a ≠ ω b) (hac : ω a ≠ ω c) (hbc : ω b ≠ ω c) :
    hypocycloidMap r ω ∈ interior (regionH r) ∧
      ∃ ω' ∈ paramN r, Injective ω' ∧ hypocycloidMap r ω' = hypocycloidMap r ω := by
  obtain ⟨hω1, hω2⟩ := mem_paramN_iff.mp hω
  let θ : Fin r → ℝ := fun j ↦ Complex.arg (ω j)
  have hlift : hypocycloidLift θ = ω := funext fun j ↦ exp_I_arg_eq_of_norm_eq_one (hω1 j)
  let ca := hypocycloidDV θ (Pi.single a 1)
  let cb := hypocycloidDV θ (Pi.single b 1)
  let cc := hypocycloidDV θ (Pi.single c 1)
  have hca1 : ca.1 = 1 := by simp [ca, hypocycloidDV_single]
  have hcb1 : cb.1 = 1 := by simp [cb, hypocycloidDV_single]
  have hcc1 : cc.1 = 1 := by simp [cc, hypocycloidDV_single]
  have hpt : ∀ k : Fin r, hypocycloidDV θ (Pi.single k 1) = (1, -(ω k).im, (ω k).re) := by
    intro k
    have hk := exp_I_arg_eq_of_norm_eq_one (hω1 k)
    change Complex.exp (Complex.I * ↑(θ k)) = ω k at hk
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hk
    have hre : (ω k).re = Real.cos (θ k) := by
      have h := (congrArg Complex.re hk).symm
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] at h
      linarith
    have him : (ω k).im = Real.sin (θ k) := by
      have h := (congrArg Complex.im hk).symm
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] at h
      linarith
    simp [hypocycloidDV_single, hre, him]
  have hdet : (cb.2.1 - ca.2.1) * (cc.2.2 - ca.2.2) -
      (cb.2.2 - ca.2.2) * (cc.2.1 - ca.2.1) ≠ 0 := by
    rw [show ca = (1, -(ω a).im, (ω a).re) from hpt a,
      show cb = (1, -(ω b).im, (ω b).re) from hpt b,
      show cc = (1, -(ω c).im, (ω c).re) from hpt c]
    intro hcol
    have hcol' : (ω b - ω a).re * (ω c - ω a).im - (ω b - ω a).im * (ω c - ω a).re = 0 := by
      simp only [Complex.sub_re, Complex.sub_im] at hcol ⊢; linarith
    rcases unit_circle_not_collinear (hω1 a) (hω1 b) (hω1 c) hcol' with h1 | h2 | h3
    · exact hab h1
    · exact hac h2
    · exact hbc h3
  let L : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) := equiv3D ca cb cc hca1 hcb1 hcc1 hdet
  let g : (ℝ × ℝ × ℝ) →L[ℝ] (Fin r → ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single a 1)).comp
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single b 1)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single c 1)).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hL : (hypocycloidDV θ).comp g = (L : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext; rintro ⟨y₁, y₂, y₃⟩
    simp [g, L, equiv3D_apply, ca, cb, cc]
  have hker : ∀ j k : Fin r, j ≠ k →
      Complex.exp (Complex.I * θ j) = Complex.exp (Complex.I * θ k) →
      ∃ v : Fin r → ℝ, hypocycloidDV θ v = 0 ∧ v j ≠ v k := fun j k hjk heq ↦ by
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin] at heq
    have hre : Real.cos (θ j) = Real.cos (θ k) := by
      have h := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] at h
      linarith
    have him : Real.sin (θ j) = Real.sin (θ k) := by
      have h := congrArg Complex.im heq
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] at h
      linarith
    exact ⟨Pi.single j 1 - Pi.single k 1,
      by rw [map_sub, hypocycloidDV_single, hypocycloidDV_single, hre, him, sub_self],
      by simp [hjk, hjk.symm]; norm_num⟩
  obtain ⟨hnhds, t, ht_eq, ht_inj⟩ := exists_nhds_and_injective_perturbation
    (hypocycloidV (r := r)) (hypocycloidDV θ) θ (hasStrictFDerivAt_hypocycloidV θ) g L hL hker
  have hsum_prod : ∀ t' : Fin r → ℝ, ∑ j, t' j = ∑ j, θ j → ∏ j, hypocycloidLift t' j = 1 := by
    intro t' hsum
    have hprod : ∏ j, hypocycloidLift t' j = Complex.exp (Complex.I * ∑ j, t' j) := by
      push_cast; simp only [hypocycloidLift, Finset.mul_sum, Complex.exp_sum]
    have hprodθ : ∏ j, hypocycloidLift θ j = Complex.exp (Complex.I * ∑ j, θ j) := by
      push_cast; simp only [hypocycloidLift, Finset.mul_sum, Complex.exp_sum]
    rw [hprod, hsum, ← hprodθ, hlift, hω2]
  refine ⟨?_, hypocycloidLift t, mem_paramN_iff.mpr ⟨fun j ↦ Complex.norm_exp_I_mul_ofReal (t j),
    hsum_prod t (congrArg Prod.fst ht_eq)⟩, ht_inj, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    let emb : ℂ → ℝ × ℝ × ℝ := fun T ↦ (∑ j, θ j, Complex.equivRealProdCLM T)
    have hemb0 : emb (hypocycloidMap r ω) = hypocycloidV θ := by
      refine Prod.ext rfl ?_
      rw [hypocycloidV_snd_eq, hlift]
    have hemb_tend : Tendsto emb (𝓝 (hypocycloidMap r ω)) (𝓝 (hypocycloidV θ)) := by
      rw [← hemb0]
      exact continuousAt_const.prodMk Complex.equivRealProdCLM.continuous.continuousAt
    have hev : ∀ᶠ T in 𝓝 (hypocycloidMap r ω), ∃ t' : Fin r → ℝ, hypocycloidV t' = emb T :=
      hemb_tend.eventually hnhds
    refine hev.mono fun T ⟨t', ht'⟩ ↦ ?_
    refine mem_regionH_iff.mpr ⟨hypocycloidLift t', ⟨fun j ↦ Complex.norm_exp_I_mul_ofReal (t' j),
      hsum_prod t' (congrArg Prod.fst ht')⟩, ?_⟩
    have h2 : Complex.equivRealProdCLM (hypocycloidMap r (hypocycloidLift t')) =
        Complex.equivRealProdCLM T := by
      rw [← hypocycloidV_snd_eq]; exact congrArg Prod.snd ht'
    rw [hypocycloidMap_apply] at h2
    exact Complex.equivRealProdCLM.injective h2
  · have ht2 := congrArg Prod.snd ht_eq
    rw [hypocycloidV_snd_eq, hypocycloidV_snd_eq, hlift] at ht2
    exact Complex.equivRealProdCLM.injective ht2

private lemma two_distinct_unit_circle_symm {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ v) :
    ∃ θ α : ℝ, α ∈ Ioo 0 Real.pi ∧
      ((u = Complex.exp (Complex.I * (θ + α)) ∧ v = Complex.exp (Complex.I * (θ - α))) ∨
       (v = Complex.exp (Complex.I * (θ + α)) ∧ u = Complex.exp (Complex.I * (θ - α)))) := by
  let w : ℂ := u / v
  have hφ : Complex.exp (Complex.I * Complex.arg w) = w :=
    exp_I_arg_eq_of_norm_eq_one (by simp [w, hu, hv])
  have hφ_ne0 : Complex.arg w ≠ 0 := fun h ↦
    huv ((div_eq_one_iff_eq (norm_ne_zero_iff.mp (by simp [hv]))).mp
      (by simpa [h] using hφ.symm))
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by simp [hu])
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by simp [hv])
  rcases lt_or_gt_of_ne hφ_ne0 with hneg | hpos
  · let α : ℝ := -Complex.arg w / 2
    let θ : ℝ := Complex.arg u + α
    refine ⟨θ, α, ⟨by dsimp only [α]; linarith,
        by dsimp only [α]; linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]⟩,
      Or.inr ⟨?_, ?_⟩⟩
    · rw [show (θ : ℂ) + α = ↑(Complex.arg u) - ↑(Complex.arg w) by
          dsimp only [θ, α]; push_cast; ring,
        sub_eq_add_neg, mul_add, mul_neg, Complex.exp_add, Complex.exp_neg,
        exp_I_arg_eq_of_norm_eq_one hu, hφ]
      dsimp only [w]
      rw [inv_div, mul_div_cancel₀ _ hu0]
    · rw [show (θ : ℂ) - α = ↑(Complex.arg u) by dsimp only [θ, α]; push_cast; ring]
      exact (exp_I_arg_eq_of_norm_eq_one hu).symm
  · let α : ℝ := Complex.arg w / 2
    let θ : ℝ := Complex.arg v + α
    refine ⟨θ, α, ⟨by dsimp only [α]; linarith,
        by dsimp only [α]; linarith [Complex.arg_le_pi w, Real.pi_pos]⟩,
      Or.inl ⟨?_, ?_⟩⟩
    · rw [show (θ : ℂ) + α = ↑(Complex.arg v) + ↑(Complex.arg w) by
          dsimp only [θ, α]; push_cast; ring,
        mul_add, Complex.exp_add, exp_I_arg_eq_of_norm_eq_one hv, hφ]
      simp [w, mul_div_cancel₀ _ hv0]
    · rw [show (θ : ℂ) - α = ↑(Complex.arg v) by dsimp only [θ, α]; push_cast; ring]
      exact (exp_I_arg_eq_of_norm_eq_one hv).symm

private lemma exp_I_add_exp_I_sub (θ t : ℝ) :
    Complex.exp (Complex.I * (θ + t)) + Complex.exp (Complex.I * (θ - t)) =
      Complex.exp (Complex.I * θ) * (2 * Real.cos t) := by
  rw [show Complex.I * (↑θ + ↑t) = Complex.I * ↑θ + ↑t * Complex.I by ring,
    show Complex.I * (↑θ - ↑t) = Complex.I * ↑θ + ↑(-t) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, ← mul_add, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma sum_eq_four_add_erase {r : ℕ} (f : Fin r → ℂ)
    {p₁ p₂ q₁ q₂ : Fin r} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ q₁) (h14 : p₁ ≠ q₂)
    (h23 : p₂ ≠ q₁) (h24 : p₂ ≠ q₂) (h34 : q₁ ≠ q₂) :
    ∑ j : Fin r, f j = f p₁ + f p₂ + f q₁ + f q₂ +
      ∑ j ∈ (((Finset.univ.erase p₁).erase p₂).erase q₁).erase q₂, f j := by
  have hp1 : p₁ ∈ Finset.univ := Finset.mem_univ _
  have hp2 : p₂ ∈ Finset.univ.erase p₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
  have hq1 : q₁ ∈ (Finset.univ.erase p₁).erase p₂ :=
    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩
  have hq2 : q₂ ∈ ((Finset.univ.erase p₁).erase p₂).erase q₁ := Finset.mem_erase.mpr
    ⟨h34.symm, Finset.mem_erase.mpr ⟨h24.symm, Finset.mem_erase.mpr ⟨h14.symm, Finset.mem_univ _⟩⟩⟩
  rw [← Finset.add_sum_erase _ f hp1, ← Finset.add_sum_erase _ f hp2,
    ← Finset.add_sum_erase _ f hq1, ← Finset.add_sum_erase _ f hq2]; ring

private lemma prod_eq_four_mul_erase {r : ℕ} (f : Fin r → ℂ)
    {p₁ p₂ q₁ q₂ : Fin r} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ q₁) (h14 : p₁ ≠ q₂)
    (h23 : p₂ ≠ q₁) (h24 : p₂ ≠ q₂) (h34 : q₁ ≠ q₂) :
    ∏ j : Fin r, f j = f p₁ * f p₂ * f q₁ * f q₂ *
      ∏ j ∈ (((Finset.univ.erase p₁).erase p₂).erase q₁).erase q₂, f j := by
  have hp1 : p₁ ∈ Finset.univ := Finset.mem_univ _
  have hp2 : p₂ ∈ Finset.univ.erase p₁ := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩
  have hq1 : q₁ ∈ (Finset.univ.erase p₁).erase p₂ :=
    Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩
  have hq2 : q₂ ∈ ((Finset.univ.erase p₁).erase p₂).erase q₁ := Finset.mem_erase.mpr
    ⟨h34.symm, Finset.mem_erase.mpr ⟨h24.symm, Finset.mem_erase.mpr ⟨h14.symm, Finset.mem_univ _⟩⟩⟩
  rw [← Finset.mul_prod_erase _ f hp1, ← Finset.mul_prod_erase _ f hp2,
    ← Finset.mul_prod_erase _ f hq1, ← Finset.mul_prod_erase _ f hq2]; ring

private lemma hypocycloid_reduction_to_three_distinct {r : ℕ} (hr : 2 ≤ r) {ω : Fin r → ℂ}
    (hω : ω ∈ paramN r \ exceptionalY r) :
    ∃ ω' ∈ paramN r, hypocycloidMap r ω' = hypocycloidMap r ω ∧
      ∃ a b c : Fin r, ω' a ≠ ω' b ∧ ω' a ≠ ω' c ∧ ω' b ≠ ω' c := by
  have hN : ω ∈ paramN r := hω.1
  obtain ⟨hN1, hN2⟩ := mem_paramN_iff.mp hN
  have hnotY : ω ∉ exceptionalY r := hω.2
  let S : Finset ℂ := Finset.image ω Finset.univ
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨ω ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hS_ne1 : S.card ≠ 1 := by
    intro hcard1
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
    have hconst : ∀ j, ω j = p := fun j ↦ by
      have hmem : ω j ∈ S := Finset.mem_image_of_mem ω (Finset.mem_univ j)
      rwa [hp, Finset.mem_singleton] at hmem
    have hpr : p ^ r = 1 := by
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hconst] using hN2
    have hj0 : ω ⟨0, by omega⟩ = (p ^ (r - 1))⁻¹ := by
      rw [hconst]
      exact eq_inv_of_mul_eq_one_left
        (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r), hpr])
    exact hnotY (mem_exceptionalY_iff.mpr ⟨⟨hN1, hN2⟩, p, ⟨0, by omega⟩,
      by simpa [hconst ⟨0, by omega⟩] using hN1 ⟨0, by omega⟩, hj0, fun j _ ↦ hconst j⟩)
  by_cases hS3 : 3 ≤ S.card
  · obtain ⟨u, huS, v, hvS, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have h2 : 0 < ((S.erase u).erase v).card := by
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huS]; omega
    obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp h2
    have hwu : w ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
    have hwv : w ≠ v := Finset.ne_of_mem_erase hw_mem
    have hwS : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw_mem)
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp huS
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hvS
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hwS
    exact ⟨ω, hN, rfl, a, b, c, ha.symm ▸ hb.symm ▸ huv, ha.symm ▸ hc.symm ▸ hwu.symm,
      hb.symm ▸ hc.symm ▸ hwv.symm⟩
  · obtain ⟨u, v, huv, hSuv⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
    have hmem : ∀ j : Fin r, ω j = u ∨ ω j = v := fun j ↦ by
      have hm : ω j ∈ S := Finset.mem_image_of_mem ω (Finset.mem_univ j)
      rw [hSuv] at hm; simpa using hm
    have hcard_ne_one : ∀ x y : ℂ, (∀ j : Fin r, ω j = x ∨ ω j = y) → y ∈ S →
        (Finset.univ.filter fun j : Fin r ↦ ω j = x).card ≠ 1 := by
      intro x y hxy hyS hcard1
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard1
      have hj₀_mem : j₀ ∈ Finset.univ.filter (fun j : Fin r ↦ ω j = x) := by
        rw [hj₀]; exact Finset.mem_singleton_self j₀
      have hjx : ω j₀ = x := (Finset.mem_filter.mp hj₀_mem).2
      have hrest : ∀ j ≠ j₀, ω j = y := fun j hj ↦ (hxy j).resolve_left fun hx ↦ by
        have hmem : j ∈ Finset.univ.filter (fun k : Fin r ↦ ω k = x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩
        rw [hj₀, Finset.mem_singleton] at hmem
        exact hj hmem
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hyS
      have hprod_y : ∏ j ∈ Finset.univ.erase j₀, ω j = y ^ (r - 1) := by
        rw [Finset.prod_congr rfl fun j hj ↦ hrest j (Finset.ne_of_mem_erase hj),
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
          Fintype.card_fin]
      have hprod1 : x * y ^ (r - 1) = 1 := by
        calc x * y ^ (r - 1) = ω j₀ * ∏ j ∈ Finset.univ.erase j₀, ω j := by rw [hjx, hprod_y]
          _ = ∏ j, ω j := Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)
          _ = 1 := hN2
      exact hnotY (mem_exceptionalY_iff.mpr
        ⟨⟨hN1, hN2⟩, y, j₀, hk ▸ hN1 k, hjx.trans (eq_inv_of_mul_eq_one_left hprod1), hrest⟩)
    let A : Finset (Fin r) := Finset.univ.filter fun j ↦ ω j = u
    let B : Finset (Fin r) := Finset.univ.filter fun j ↦ ω j = v
    have hA_pos : 0 < A.card := by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (by rw [hSuv]; simp : u ∈ S)
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    have hB_pos : 0 < B.card := by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (by rw [hSuv]; simp : v ∈ S)
      exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    have hA_ne1 : A.card ≠ 1 := hcard_ne_one u v hmem (by rw [hSuv]; simp)
    have hB_ne1 : B.card ≠ 1 := hcard_ne_one v u (fun j ↦ (hmem j).symm) (by rw [hSuv]; simp)
    obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have ha₁_eq : ω a₁ = u := (Finset.mem_filter.mp ha₁).2
    have ha₂_eq : ω a₂ = u := (Finset.mem_filter.mp ha₂).2
    have hb₁_eq : ω b₁ = v := (Finset.mem_filter.mp hb₁).2
    have hb₂_eq : ω b₂ = v := (Finset.mem_filter.mp hb₂).2
    obtain ⟨θ, α, hα_mem, hcases⟩ :=
      two_distinct_unit_circle_symm (ha₁_eq ▸ hN1 a₁) (hb₁_eq ▸ hN1 b₁) huv
    have hquad : ∃ p₁ p₂ q₁ q₂ : Fin r,
        p₁ ≠ p₂ ∧ p₁ ≠ q₁ ∧ p₁ ≠ q₂ ∧ p₂ ≠ q₁ ∧ p₂ ≠ q₂ ∧ q₁ ≠ q₂ ∧
        ω p₁ = Complex.exp (Complex.I * (θ + α)) ∧ ω p₂ = Complex.exp (Complex.I * (θ + α)) ∧
        ω q₁ = Complex.exp (Complex.I * (θ - α)) ∧ ω q₂ = Complex.exp (Complex.I * (θ - α)) := by
      rcases hcases with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
      · exact ⟨a₁, a₂, b₁, b₂, ha₁₂, fun h ↦ huv (ha₁_eq.symm.trans (h ▸ hb₁_eq)),
          fun h ↦ huv (ha₁_eq.symm.trans (h ▸ hb₂_eq)),
          fun h ↦ huv (ha₂_eq.symm.trans (h ▸ hb₁_eq)),
          fun h ↦ huv (ha₂_eq.symm.trans (h ▸ hb₂_eq)), hb₁₂,
          ha₁_eq.trans hu', ha₂_eq.trans hu', hb₁_eq.trans hv', hb₂_eq.trans hv'⟩
      · exact ⟨b₁, b₂, a₁, a₂, hb₁₂, fun h ↦ huv (ha₁_eq.symm.trans (h ▸ hb₁_eq)),
          fun h ↦ huv (ha₂_eq.symm.trans (h ▸ hb₁_eq)),
          fun h ↦ huv (ha₁_eq.symm.trans (h ▸ hb₂_eq)),
          fun h ↦ huv (ha₂_eq.symm.trans (h ▸ hb₂_eq)), ha₁₂,
          hb₁_eq.trans hv', hb₂_eq.trans hv', ha₁_eq.trans hu', ha₂_eq.trans hu'⟩
    obtain ⟨p₁, p₂, q₁, q₂, h12, h13, h14, h23, h24, h34, hp1, hp2, hq1, hq2⟩ := hquad
    have hcos_gt : -1 < Real.cos α := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hα_mem.1.le, hα_mem.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα_mem.2
    have h2cos : -1 < 2 * Real.cos α - Real.cos α := by linarith [hcos_gt]
    have hlt_neg1 : ∀ᶠ t in 𝓝 α, -1 < 2 * Real.cos α - Real.cos t :=
      (continuousAt_const.sub Real.continuous_cos.continuousAt).eventually
        (Ioi_mem_nhds h2cos)
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hlt_neg1
    let x : ℝ := α - min (α / 2) (δ / 2)
    have hx_pos : 0 < x := by
      have := min_le_left (α / 2) (δ / 2); dsimp only [x]; linarith [hα_mem.1]
    have hx_lt_α : x < α := by
      have := lt_min (half_pos hα_mem.1) (half_pos hδpos); dsimp only [x]; linarith
    have hx_dist : dist x α < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt_α)]
      have := min_le_right (α / 2) (δ / 2); dsimp only [x]; linarith
    have hc_gt : -1 < 2 * Real.cos α - Real.cos x := hδ hx_dist
    have hc_lt_cos : 2 * Real.cos α - Real.cos x < Real.cos α := by
      linarith [Real.strictAntiOn_cos ⟨hx_pos.le, (hx_lt_α.trans hα_mem.2).le⟩
        ⟨hα_mem.1.le, hα_mem.2.le⟩ hx_lt_α]
    have hc_lt1 : 2 * Real.cos α - Real.cos x < 1 := by
      have hcos_lt1 : Real.cos α < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα_mem.1.le, hα_mem.2.le⟩ hα_mem.1
      simpa using lt_trans hc_lt_cos hcos_lt1
    let y : ℝ := Real.arccos (2 * Real.cos α - Real.cos x)
    have hy_gt_α : α < y := by
      rw [← Real.arccos_cos hα_mem.1.le hα_mem.2.le]
      exact Real.arccos_lt_arccos hc_gt.le hc_lt_cos (Real.cos_le_one α)
    have hy_lt_pi : y < Real.pi := Real.arccos_lt_pi.mpr hc_gt
    have hcos_xy : Real.cos x + Real.cos y = 2 * Real.cos α := by
      linarith [Real.cos_arccos hc_gt.le hc_lt1.le]
    let ω' : Fin r → ℂ := fun j ↦
      if j = p₁ then Complex.exp (Complex.I * (θ + x))
      else if j = p₂ then Complex.exp (Complex.I * (θ - x))
      else if j = q₁ then Complex.exp (Complex.I * (θ + y))
      else if j = q₂ then Complex.exp (Complex.I * (θ - y))
      else ω j
    have hω'_p1 : ω' p₁ = Complex.exp (Complex.I * (θ + x)) := by simp [ω']
    have hω'_p2 : ω' p₂ = Complex.exp (Complex.I * (θ - x)) := by simp [ω', h12.symm]
    have hω'_q1 : ω' q₁ = Complex.exp (Complex.I * (θ + y)) := by simp [ω', h13.symm, h23.symm]
    have hω'_q2 : ω' q₂ = Complex.exp (Complex.I * (θ - y)) := by
      simp [ω', h14.symm, h24.symm, h34.symm]
    have hω'_rest : ∀ j ∈ (((Finset.univ.erase p₁).erase p₂).erase q₁).erase q₂, ω' j = ω j := by
      intro j hj
      have h4 : j ≠ q₂ := Finset.ne_of_mem_erase hj
      have h3 : j ≠ q₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have h2 : j ≠ p₂ :=
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
      have h1 : j ≠ p₁ := Finset.ne_of_mem_erase
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)))
      simp [ω', h1, h2, h3, h4]
    have hnorm' : ∀ j, ‖ω' j‖ = 1 := fun j ↦ by
      dsimp only [ω']
      split_ifs
      · rw [← Complex.ofReal_add]; exact Complex.norm_exp_I_mul_ofReal _
      · rw [← Complex.ofReal_sub]; exact Complex.norm_exp_I_mul_ofReal _
      · rw [← Complex.ofReal_add]; exact Complex.norm_exp_I_mul_ofReal _
      · rw [← Complex.ofReal_sub]; exact Complex.norm_exp_I_mul_ofReal _
      · exact hN1 j
    have hprod' : ∏ j : Fin r, ω' j = 1 := by
      rw [prod_eq_four_mul_erase ω' h12 h13 h14 h23 h24 h34, Finset.prod_congr rfl hω'_rest,
        ← hN2, prod_eq_four_mul_erase ω h12 h13 h14 h23 h24 h34]
      congr 1; rw [hω'_p1, hω'_p2, hω'_q1, hω'_q2, hp1, hp2, hq1, hq2]
      simp only [← Complex.exp_add]; congr 1; ring
    have hsum' : hypocycloidMap r ω' = hypocycloidMap r ω := by
      rw [hypocycloidMap_apply, hypocycloidMap_apply,
        sum_eq_four_add_erase ω' h12 h13 h14 h23 h24 h34,
        Finset.sum_congr rfl hω'_rest, sum_eq_four_add_erase ω h12 h13 h14 h23 h24 h34]
      congr 1; rw [hω'_p1, hω'_p2, hω'_q1, hω'_q2, hp1, hp2, hq1, hq2]
      have hgrp : ∀ a b : ℂ, a + a + b + b = (a + b) + (a + b) := fun _ _ ↦ by ring
      rw [add_assoc (Complex.exp (Complex.I * (↑θ + ↑x)) + Complex.exp (Complex.I * (↑θ - ↑x))),
        hgrp, exp_I_add_exp_I_sub θ x, exp_I_add_exp_I_sub θ y, exp_I_add_exp_I_sub θ α]
      have hcosC : (Real.cos x : ℂ) + Real.cos y = 2 * Real.cos α := by exact_mod_cast hcos_xy
      linear_combination (2 * Complex.exp (Complex.I * θ)) * hcosC
    have hne_exp : ∀ a b : ℝ, a ∈ Ioo (-Real.pi) Real.pi → b ∈ Ioo (-Real.pi) Real.pi →
        a ≠ b → Complex.exp (Complex.I * (θ + a)) ≠ Complex.exp (Complex.I * (θ + b)) := by
      intro a b ha hb hab heq
      have h1 : Complex.exp (Complex.I * (↑θ + ↑a)) =
          Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * a) := by
        rw [mul_add, Complex.exp_add]
      have h2 : Complex.exp (Complex.I * (↑θ + ↑b)) =
          Complex.exp (Complex.I * θ) * Complex.exp (Complex.I * b) := by
        rw [mul_add, Complex.exp_add]
      have heq_ab : Complex.exp (Complex.I * a) = Complex.exp (Complex.I * b) :=
        mul_left_cancel₀ (Complex.exp_ne_zero _) (by rwa [h1, h2] at heq)
      exact hab (Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith)
        ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩
        (Subtype.ext (by simpa [Circle.coe_exp, mul_comm] using heq_ab)))
    have hx_in : x ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], lt_trans hx_lt_α hα_mem.2⟩
    have hnx_in : -x ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, hx_lt_α, hα_mem.2], by linarith⟩
    have hy_in : y ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, hα_mem.1], hy_lt_pi⟩
    refine ⟨ω', mem_paramN_iff.mpr ⟨hnorm', hprod'⟩, hsum', p₁, p₂, q₁, ?_, ?_, ?_⟩
    · rw [hω'_p1, hω'_p2]
      simpa [sub_eq_add_neg] using hne_exp x (-x) hx_in hnx_in (by linarith)
    · rw [hω'_p1, hω'_q1]; exact hne_exp x y hx_in hy_in (by linarith)
    · rw [hω'_p2, hω'_q1]
      simpa [sub_eq_add_neg] using hne_exp (-x) y hnx_in hy_in (by linarith)

/-- For `2 ≤ r` and `ω ∈ paramN r \ exceptionalY r`, the image `hypocycloidMap r ω` is an
interior point of `regionH r`. -/
theorem hypocycloidMap_mem_interior_regionH {r : ℕ} (hr : 2 ≤ r) {ω : Fin r → ℂ}
    (hω : ω ∈ paramN r \ exceptionalY r) :
    hypocycloidMap r ω ∈ interior (regionH r) := by
  obtain ⟨ω', hω'N, hmap, a, b, c, hab, hac, hbc⟩ :=
    hypocycloid_reduction_to_three_distinct hr hω
  rw [← hmap]; exact (hypocycloid_rank3_properties hω'N hab hac hbc).1

/-- For `2 ≤ r` and `ω ∈ paramN r \ exceptionalY r`, there exists an injective parameter
`ω' ∈ paramN r` with `hypocycloidMap r ω' = hypocycloidMap r ω`. -/
theorem exists_injective_hypocycloidMap_eq {r : ℕ} (hr : 2 ≤ r) {ω : Fin r → ℂ}
    (hω : ω ∈ paramN r \ exceptionalY r) :
    ∃ ω' ∈ paramN r, Injective ω' ∧ hypocycloidMap r ω' = hypocycloidMap r ω := by
  obtain ⟨ω', hω'N, hmap, a, b, c, hab, hac, hbc⟩ :=
    hypocycloid_reduction_to_three_distinct hr hω
  obtain ⟨ω'', hω''N, hω''inj, hω''eq⟩ := (hypocycloid_rank3_properties hω'N hab hac hbc).2
  exact ⟨ω'', hω''N, hω''inj, hω''eq.trans hmap⟩

/-- For `3 ≤ r`, the distinct-parameter region `regionHDist r` lies in the interior of
`regionH r`. -/
theorem regionHDist_subset_interior_regionH {r : ℕ} (hr : 3 ≤ r) :
    regionHDist r ⊆ interior (regionH r) := by
  intro T hT
  rw [mem_regionHDist_iff] at hT
  obtain ⟨ω, ⟨hωN, hinj⟩, rfl⟩ := hT
  rw [← hypocycloidMap_apply r ω]
  refine hypocycloidMap_mem_interior_regionH (by omega) ⟨mem_paramN_iff.mpr hωN, fun hY ↦ ?_⟩
  rw [mem_exceptionalY_iff] at hY
  obtain ⟨_, p, j₀, _, _, hrest⟩ := hY
  have hcard : 2 ≤ (Finset.univ.erase j₀ : Finset (Fin r)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase j₀).card)
  exact hj₁₂ (hinj ((hrest j₁ (Finset.ne_of_mem_erase hj₁)).trans
    (hrest j₂ (Finset.ne_of_mem_erase hj₂)).symm))

end Papers.arxiv_2610_17565

end
