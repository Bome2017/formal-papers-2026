module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28114.BraidedFourPoint
public import Papers.arxiv_2604_28114.StandardCorrelators

/-!
# Braided 4-Point Symmetries, Errata 6–7, and Section 4 Comparison

Formalization of Sections 3.2 (4-point symmetries & errata) and Section 4 (`Final remarks`) of
`arXiv:2604.28114v1`, using standard Lean axioms:

1. **HPT phase uniqueness & braided `S₄` covariance (`\label{DDSDSbraided}` L818–823)**:
   `braidedC4Amplitude_hpt_phase_unique`, channel swap symmetries,
   `braidedC4Amplitude_braided_perm`, and `λ = 0` reduction `braidedC4Amplitude_zero_param`.
2. **Errata 6–7 (`\label{DDSDSbraided}` L820–822)**: vertex-index and omitted internal sign
   refutation (`erratum_braidedC4_internal_sign_ne`) and denominator-sign / missing `-i ε`
   refutation (`erratum_braidedC4_denom_ne`).
3. **Section 4 structural comparison (`L126`, `L903`)**: `braided_vs_std_four_point_structure`
   contrasting the two inequivalent standard plane-wave classes against the single braided
   cylindrical class with unique external phase.
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped BigOperators Real SchwartzMap

namespace Papers.arxiv_2604_28114

/-! ### 1. Braided 4-point HPT phase uniqueness and `S₄` permutation symmetry -/

/-- HPT connection (`\label{DDSDSbraided}` L818): under `∑ (p i).kz = 0` and `∑ (p i).l = 0`,
all `24` Wick contractions in all three `(s, t, u)` channels carry the single external phase
`exp (-i * braidPhaseFin lam p)`, and all internal propagator `(-1)^(p i).l` factors cancel. -/
theorem braidedC4Amplitude_hpt_phase_unique (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p : Fin 4 → CylMomentum} (hkz : ∑ i : Fin 4, (p i).kz = 0)
    (hl : ∑ i : Fin 4, (p i).l = 0) :
    (∀ σ : Equiv.Perm (Fin 4),
      braidedHPT4ChannelPhase lam p σ = Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ))) ∧
    braidedHPT4ChannelPhases lam p =
      (Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)),
       Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)),
       Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ))) ∧
    ((-1 : ℂ) ^ (p 0).l * (-1 : ℂ) ^ (p 1).l * (-1 : ℂ) ^ (p 2).l * (-1 : ℂ) ^ (p 3).l = 1) ∧
    braidedC4Amplitude lam g m eps heps hbar p =
      (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
        (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
        Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) *
        (braidedC4ChannelIntegral m eps (p 0) (p 1) (p 2) (p 3) +
         braidedC4ChannelIntegral m eps (p 0) (p 2) (p 1) (p 3) +
         braidedC4ChannelIntegral m eps (p 0) (p 3) (p 1) (p 2)) := by
  have hl4 : (p 0).l + (p 1).l + (p 2).l + (p 3).l = 0 := by
    simpa [Fin.sum_univ_four, add_assoc] using hl
  exact ⟨fun σ ↦ braidedHPT4ChannelPhase_eq_external lam hkz hl σ,
    braidedHPT4ChannelPhases_eq lam hkz hl,
    braidedHPT4_neg_one_pow_cancel hl4,
    braidedC4Amplitude_of_sum_zero lam g m eps heps hbar hl⟩

theorem braidedC4ChannelIntegral_swap_left (m eps : ℝ) (p_a p_b p_c p_d : CylMomentum) :
    braidedC4ChannelIntegral m eps p_a p_b p_c p_d =
      braidedC4ChannelIntegral m eps p_b p_a p_c p_d := by
  simp only [braidedC4ChannelIntegral_def, braidedC4ChannelIntegrand_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun α_k _ ↦ ?_
  rw [braidedC4PropDenom_symm m eps p_a p_b α_k,
    cylTripleBessel_swap₁₂ p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k,
    add_comm p_a.l p_b.l]

theorem braidedC4ChannelIntegral_swap_right (m eps : ℝ) (p_a p_b p_c p_d : CylMomentum) :
    braidedC4ChannelIntegral m eps p_a p_b p_c p_d =
      braidedC4ChannelIntegral m eps p_a p_b p_d p_c := by
  simp only [braidedC4ChannelIntegral_def, braidedC4ChannelIntegrand_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun α_k _ ↦ ?_
  rw [cylTripleBessel_swap₁₂ p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k,
    add_comm p_c.l p_d.l]

theorem braidedC4ChannelIntegral_swap_sides (m eps : ℝ) {p_a p_b p_c p_d : CylMomentum}
    (hE : p_a.E + p_b.E + p_c.E + p_d.E = 0)
    (hkz : p_a.kz + p_b.kz + p_c.kz + p_d.kz = 0)
    (hl : p_a.l + p_b.l + p_c.l + p_d.l = 0) :
    braidedC4ChannelIntegral m eps p_a p_b p_c p_d =
      braidedC4ChannelIntegral m eps p_c p_d p_a p_b := by
  have hpow : (-1 : ℂ) ^ (p_a.l + p_b.l) = (-1 : ℂ) ^ (p_c.l + p_d.l) := by
    have h : p_a.l + p_b.l = -(p_c.l + p_d.l) := by omega
    rw [h, zpow_neg]
    rcases Int.even_or_odd (p_c.l + p_d.l) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, ← two_mul, zpow_mul]; norm_num
    · rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num
  simp only [braidedC4ChannelIntegral_def, braidedC4ChannelIntegrand_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun α_k _ ↦ ?_
  rw [braidedC4PropDenom_opp m eps hE hkz α_k, hpow]
  ring

private lemma braidedC4_three_channel_sum_perm (m eps : ℝ) {p : Fin 4 → CylMomentum}
    (hE : ∑ i : Fin 4, (p i).E = 0) (hkz : ∑ i : Fin 4, (p i).kz = 0)
    (hl : ∑ i : Fin 4, (p i).l = 0) (σ : Equiv.Perm (Fin 4)) :
    braidedC4ChannelIntegral m eps (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)) +
      braidedC4ChannelIntegral m eps (p (σ 0)) (p (σ 2)) (p (σ 1)) (p (σ 3)) +
      braidedC4ChannelIntegral m eps (p (σ 0)) (p (σ 3)) (p (σ 1)) (p (σ 2)) =
    braidedC4ChannelIntegral m eps (p 0) (p 1) (p 2) (p 3) +
      braidedC4ChannelIntegral m eps (p 0) (p 2) (p 1) (p 3) +
      braidedC4ChannelIntegral m eps (p 0) (p 3) (p 1) (p 2) := by
  let I : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ := fun a b c d ↦
    braidedC4ChannelIntegral m eps (p a) (p b) (p c) (p d)
  let T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ := fun a b c d ↦
    I a b c d + I a c b d + I a d b c
  change T (σ 0) (σ 1) (σ 2) (σ 3) = T 0 1 2 3
  have hL : ∀ a b c d, I a b c d = I b a c d := fun a b c d ↦
    braidedC4ChannelIntegral_swap_left m eps (p a) (p b) (p c) (p d)
  have hR : ∀ a b c d, I a b c d = I a b d c := fun a b c d ↦
    braidedC4ChannelIntegral_swap_right m eps (p a) (p b) (p c) (p d)
  have hT23 : ∀ a b c d, T a b c d = T a c b d := fun a b c d ↦ by
    dsimp only [T]; rw [hR a d b c]; ring
  have hT34 : ∀ a b c d, T a b c d = T a b d c := fun a b c d ↦ by
    dsimp only [T]; rw [hR a b c d]; ring
  have hsum : ∀ {M : Type} [AddCommMonoid M] {x y z w : Fin 4},
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      ∀ (f : Fin 4 → M), (∑ i : Fin 4, f i = 0) → f x + f y + f z + f w = 0 := by
    intro M _ x y z w hxy hxz hxw hyz hyw hzw f hf
    let g : Fin 4 → Fin 4
      | ⟨0, _⟩ => x
      | ⟨1, _⟩ => y
      | ⟨2, _⟩ => z
      | ⟨3, _⟩ => w
    have hinj : Function.Injective g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [g] at hij <;>
        (first
        | rfl | exact absurd hij hxy | exact absurd hij hxz | exact absurd hij hxw
        | exact absurd hij hyz | exact absurd hij hyw | exact absurd hij hzw
        | exact absurd hij.symm hxy | exact absurd hij.symm hxz | exact absurd hij.symm hxw
        | exact absurd hij.symm hyz | exact absurd hij.symm hyw | exact absurd hij.symm hzw)
    let e : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj)
    have h0 : e 0 = x := rfl
    have h1 : e 1 = y := rfl
    have h2 : e 2 = z := rfl
    have h3 : e 3 = w := rfl
    have he := (Fintype.sum_equiv e (fun i ↦ f (e i)) f (fun _ ↦ rfl)).trans hf
    rwa [Fin.sum_univ_four, h0, h1, h2, h3] at he
  have hS : ∀ {a b c d : Fin 4}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      I a b c d = I c d a b := fun {a b c d} h1 h2 h3 h4 h5 h6 ↦
    braidedC4ChannelIntegral_swap_sides m eps
      (hsum h1 h2 h3 h4 h5 h6 (fun i ↦ (p i).E) hE)
      (hsum h1 h2 h3 h4 h5 h6 (fun i ↦ (p i).kz) hkz)
      (hsum h1 h2 h3 h4 h5 h6 (fun i ↦ (p i).l) hl)
  have hT12 : ∀ {a b c d : Fin 4}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      T a b c d = T b a c d := fun {a b c d} h1 h2 h3 h4 h5 h6 ↦ by
    dsimp only [T]
    rw [hL a b c d, hS h2 h1 h3 h4.symm h6 h5, hS h3 h1 h2 h5.symm h6.symm h4]
    ring
  have hT0 : ∀ {b c d : Fin 4}, 0 ≠ b → 0 ≠ c → 0 ≠ d → b ≠ c → b ≠ d → c ≠ d →
      T 0 b c d = T 0 1 2 3 := by
    intro b c d h0b h0c h0d hbc hbd hcd
    fin_cases b <;> fin_cases c <;> fin_cases d <;>
      first
      | exact absurd rfl h0b | exact absurd rfl h0c | exact absurd rfl h0d
      | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
      | rfl
      | exact hT34 _ _ _ _
      | exact hT23 _ _ _ _
      | exact (hT34 _ _ _ _).trans (hT23 _ _ _ _)
      | exact (hT23 _ _ _ _).trans (hT34 _ _ _ _)
      | exact ((hT34 _ _ _ _).trans (hT23 _ _ _ _)).trans (hT34 _ _ _ _)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h03 : σ 0 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  obtain ⟨k, hk⟩ := σ.surjective 0
  fin_cases k
  · change σ 0 = 0 at hk
    rw [hk] at h01 h02 h03 ⊢
    exact hT0 h01 h02 h03 h12 h13 h23
  · change σ 1 = 0 at hk
    rw [hT12 h01 h02 h03 h12 h13 h23]
    rw [hk] at h01 h12 h13 ⊢
    exact hT0 h01.symm h12 h13 h02 h03 h23
  · change σ 2 = 0 at hk
    rw [hT23 (σ 0) (σ 1) (σ 2) (σ 3), hT12 h02 h01 h03 h12.symm h23 h13]
    rw [hk] at h02 h12 h23 ⊢
    exact hT0 h02.symm h12.symm h23 h01 h03 h13
  · change σ 3 = 0 at hk
    rw [hT34 (σ 0) (σ 1) (σ 2) (σ 3), hT23 (σ 0) (σ 1) (σ 3) (σ 2),
      hT12 h03 h01 h02 h13.symm h23.symm h12]
    rw [hk] at h03 h13 h23 ⊢
    exact hT0 h03.symm h13.symm h23.symm h01 h02 h12

/-- **Braided `S₄` permutation symmetry** of `braidedC4Amplitude` under total energy,
longitudinal, and angular momentum conservation (`∑ (p i).E = 0`, `∑ (p i).kz = 0`,
`∑ (p i).l = 0`). -/
theorem braidedC4Amplitude_braided_perm (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p : Fin 4 → CylMomentum} (hE : ∑ i : Fin 4, (p i).E = 0)
    (hkz : ∑ i : Fin 4, (p i).kz = 0) (hl : ∑ i : Fin 4, (p i).l = 0)
    (σ : Equiv.Perm (Fin 4)) :
    braidedC4Amplitude lam g m eps heps hbar p =
      braidPermPhase lam p σ * braidedC4Amplitude lam g m eps heps hbar (p ∘ σ) := by
  have hlσ : ∑ i : Fin 4, ((p ∘ σ) i).l = 0 :=
    (Fintype.sum_equiv σ (fun i ↦ ((p ∘ σ) i).l) (fun i ↦ (p i).l) (fun _ ↦ rfl)).trans hl
  have hprod : (∏ i : Fin 4, cylFeynmanProp m eps heps ((p ∘ σ) i)) =
      ∏ i : Fin 4, cylFeynmanProp m eps heps (p i) :=
    Fintype.prod_equiv σ (fun i ↦ cylFeynmanProp m eps heps ((p ∘ σ) i))
      (fun i ↦ cylFeynmanProp m eps heps (p i)) (fun _ ↦ rfl)
  rw [braidedC4Amplitude_of_sum_zero lam g m eps heps hbar hl,
    braidedC4Amplitude_of_sum_zero lam g m eps heps hbar hlσ]
  change _ = braidPermPhase lam p σ *
    ((-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      (∏ i : Fin 4, cylFeynmanProp m eps heps ((p ∘ σ) i)) *
      Complex.exp (-Complex.I * (braidPhaseFin lam (p ∘ σ) : ℂ)) *
      (braidedC4ChannelIntegral m eps (p (σ 0)) (p (σ 1)) (p (σ 2)) (p (σ 3)) +
       braidedC4ChannelIntegral m eps (p (σ 0)) (p (σ 2)) (p (σ 1)) (p (σ 3)) +
       braidedC4ChannelIntegral m eps (p (σ 0)) (p (σ 3)) (p (σ 1)) (p (σ 2))))
  rw [hprod, braidedC4_three_channel_sum_perm m eps hE hkz hl σ]
  have hph := braidPermPhase_mul_exp_neg_braidPhaseFin lam p σ
  calc
    _ = (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
          (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
          (braidPermPhase lam p σ * Complex.exp (-Complex.I * (braidPhaseFin lam (p ∘ σ) : ℂ))) *
          (braidedC4ChannelIntegral m eps (p 0) (p 1) (p 2) (p 3) +
           braidedC4ChannelIntegral m eps (p 0) (p 2) (p 1) (p 3) +
           braidedC4ChannelIntegral m eps (p 0) (p 3) (p 1) (p 2)) := by rw [hph]
    _ = _ := by ring

/-- At `λ = 0`, the external braiding phase is `1` and `braidedC4Amplitude` is strictly `S₄`
permutation invariant under total momentum conservation. -/
theorem braidedC4Amplitude_zero_param (g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    {p : Fin 4 → CylMomentum} (hE : ∑ i : Fin 4, (p i).E = 0)
    (hkz : ∑ i : Fin 4, (p i).kz = 0) (hl : ∑ i : Fin 4, (p i).l = 0)
    (σ : Equiv.Perm (Fin 4)) :
    braidedC4Amplitude 0 g m eps heps hbar p =
      braidedC4Amplitude 0 g m eps heps hbar (p ∘ σ) := by
  have h := braidedC4Amplitude_braided_perm 0 g m eps heps hbar hE hkz hl σ
  have h1 : braidPermPhase 0 p σ = 1 := by
    simp [braidPermPhase_def, braidPermTwistSum_def, twistPhase_def]
  rwa [h1, one_mul] at h

/-! ### 2. Errata 6–7 (`\label{DDSDSbraided}`) and Section 4 comparison -/

/-- Literal paper integrand with omitted `(-1)^(l_a + l_b)` and erroneous third vertex index
`l_a + l_b` (keeping the true Feynman denominator `braidedC4PropDenom` to isolate Erratum 6). -/
def braidedC4WithoutInternalSignIntegrand (m eps : ℝ)
    (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) : ℂ :=
  (α_k : ℂ) *
    ((cylTripleBessel p_a.l p_b.l (p_a.l + p_b.l) p_a.α p_b.α α_k : ℝ) : ℂ) *
    ((cylTripleBessel p_c.l p_d.l (p_c.l + p_d.l) p_c.α p_d.α α_k : ℝ) : ℂ) *
    (braidedC4PropDenom m eps p_a p_b α_k)⁻¹

theorem braidedC4WithoutInternalSignIntegrand_def (m eps : ℝ)
    (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) :
    braidedC4WithoutInternalSignIntegrand m eps p_a p_b p_c p_d α_k =
      (α_k : ℂ) *
        ((cylTripleBessel p_a.l p_b.l (p_a.l + p_b.l) p_a.α p_b.α α_k : ℝ) : ℂ) *
        ((cylTripleBessel p_c.l p_d.l (p_c.l + p_d.l) p_c.α p_d.α α_k : ℝ) : ℂ) *
        (braidedC4PropDenom m eps p_a p_b α_k)⁻¹ := by rfl

/-- Single-channel radial integral of `braidedC4WithoutInternalSignIntegrand`. -/
def braidedC4WithoutInternalSignIntegral (m eps : ℝ)
    (p_a p_b p_c p_d : CylMomentum) : ℂ :=
  ∫ α_k in Ioi (0 : ℝ), braidedC4WithoutInternalSignIntegrand m eps p_a p_b p_c p_d α_k

theorem braidedC4WithoutInternalSignIntegral_def (m eps : ℝ)
    (p_a p_b p_c p_d : CylMomentum) :
    braidedC4WithoutInternalSignIntegral m eps p_a p_b p_c p_d =
      ∫ α_k in Ioi (0 : ℝ),
        braidedC4WithoutInternalSignIntegrand m eps p_a p_b p_c p_d α_k := by rfl

/-- Literal 3-channel braided amplitude without `(-1)^(l_a + l_b)` and with third index
`l_a + l_b`. -/
def braidedC4WithoutInternalSignAmplitude (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p : Fin 4 → CylMomentum) : ℂ :=
  if ∑ i : Fin 4, (p i).l = 0 then
    (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
      Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) *
      (braidedC4WithoutInternalSignIntegral m eps (p 0) (p 1) (p 2) (p 3) +
       braidedC4WithoutInternalSignIntegral m eps (p 0) (p 2) (p 1) (p 3) +
       braidedC4WithoutInternalSignIntegral m eps (p 0) (p 3) (p 1) (p 2))
  else 0

theorem braidedC4WithoutInternalSignAmplitude_def (lam g m eps : ℝ) (heps : 0 < eps)
    (hbar : ℂ) (p : Fin 4 → CylMomentum) :
    braidedC4WithoutInternalSignAmplitude lam g m eps heps hbar p =
      if ∑ i : Fin 4, (p i).l = 0 then
        (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
          (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
          Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) *
          (braidedC4WithoutInternalSignIntegral m eps (p 0) (p 1) (p 2) (p 3) +
           braidedC4WithoutInternalSignIntegral m eps (p 0) (p 2) (p 1) (p 3) +
           braidedC4WithoutInternalSignIntegral m eps (p 0) (p 3) (p 1) (p 2))
      else 0 := by rfl

/-- Literal paper denominator `(E_a + E_b)^2 + (p_az + p_bz)^2 - α_k^2 + m^2` from
`\label{DDSDSbraided}` (L820–822), carrying two wrong signs and missing `-i ε`. -/
def braidedC4PaperDenom (m : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) : ℂ :=
  (((p_a.E + p_b.E) ^ 2 + (p_a.kz + p_b.kz) ^ 2 - α_k ^ 2 + m ^ 2 : ℝ) : ℂ)

theorem braidedC4PaperDenom_def (m : ℝ) (p_a p_b : CylMomentum) (α_k : ℝ) :
    braidedC4PaperDenom m p_a p_b α_k =
      (((p_a.E + p_b.E) ^ 2 + (p_a.kz + p_b.kz) ^ 2 - α_k ^ 2 + m ^ 2 : ℝ) : ℂ) := by rfl

/-- Literal paper channel integrand from `\label{DDSDSbraided}` (L820–822). -/
def braidedC4PaperIntegrand (m : ℝ) (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) : ℂ :=
  (α_k : ℂ) *
    ((cylTripleBessel p_a.l p_b.l (p_a.l + p_b.l) p_a.α p_b.α α_k : ℝ) : ℂ) *
    ((cylTripleBessel p_c.l p_d.l (p_c.l + p_d.l) p_c.α p_d.α α_k : ℝ) : ℂ) *
    (braidedC4PaperDenom m p_a p_b α_k)⁻¹

theorem braidedC4PaperIntegrand_def (m : ℝ) (p_a p_b p_c p_d : CylMomentum) (α_k : ℝ) :
    braidedC4PaperIntegrand m p_a p_b p_c p_d α_k =
      (α_k : ℂ) *
        ((cylTripleBessel p_a.l p_b.l (p_a.l + p_b.l) p_a.α p_b.α α_k : ℝ) : ℂ) *
        ((cylTripleBessel p_c.l p_d.l (p_c.l + p_d.l) p_c.α p_d.α α_k : ℝ) : ℂ) *
        (braidedC4PaperDenom m p_a p_b α_k)⁻¹ := by rfl

/-- Literal paper channel radial integral from `\label{DDSDSbraided}` (L820–822). -/
def braidedC4PaperIntegral (m : ℝ) (p_a p_b p_c p_d : CylMomentum) : ℂ :=
  ∫ α_k in Ioi (0 : ℝ), braidedC4PaperIntegrand m p_a p_b p_c p_d α_k

theorem braidedC4PaperIntegral_def (m : ℝ) (p_a p_b p_c p_d : CylMomentum) :
    braidedC4PaperIntegral m p_a p_b p_c p_d =
      ∫ α_k in Ioi (0 : ℝ), braidedC4PaperIntegrand m p_a p_b p_c p_d α_k := by rfl

/-- Literal paper 4-point braided amplitude from `\label{DDSDSbraided}` (L818–823). -/
def braidedC4PaperAmplitude (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p : Fin 4 → CylMomentum) : ℂ :=
  if ∑ i : Fin 4, (p i).l = 0 then
    (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
      Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) *
      (braidedC4PaperIntegral m (p 0) (p 1) (p 2) (p 3) +
       braidedC4PaperIntegral m (p 0) (p 2) (p 1) (p 3) +
       braidedC4PaperIntegral m (p 0) (p 3) (p 1) (p 2))
  else 0

theorem braidedC4PaperAmplitude_def (lam g m eps : ℝ) (heps : 0 < eps) (hbar : ℂ)
    (p : Fin 4 → CylMomentum) :
    braidedC4PaperAmplitude lam g m eps heps hbar p =
      if ∑ i : Fin 4, (p i).l = 0 then
        (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
          (∏ i : Fin 4, cylFeynmanProp m eps heps (p i)) *
          Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) *
          (braidedC4PaperIntegral m (p 0) (p 1) (p 2) (p 3) +
           braidedC4PaperIntegral m (p 0) (p 2) (p 1) (p 3) +
           braidedC4PaperIntegral m (p 0) (p 3) (p 1) (p 2))
      else 0 := by rfl

private lemma cylTripleBessel_pair_wrongIdx_eq (p_a p_b p_c p_d : CylMomentum)
    (hl : p_a.l + p_b.l + p_c.l + p_d.l = 0)
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α)
    {α_k : ℝ} (hk : 0 < α_k)
    (h1 : p_a.α + p_b.α ≠ α_k ∧ p_a.α + α_k ≠ p_b.α ∧ p_b.α + α_k ≠ p_a.α)
    (h2 : p_c.α + p_d.α ≠ α_k ∧ p_c.α + α_k ≠ p_d.α ∧ p_d.α + α_k ≠ p_c.α) :
    cylTripleBessel p_a.l p_b.l (p_a.l + p_b.l) p_a.α p_b.α α_k *
        cylTripleBessel p_c.l p_d.l (p_c.l + p_d.l) p_c.α p_d.α α_k =
      cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k *
        cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k := by
  have hA := cylTripleBessel_neg_third_of_nondegenerate p_a.l p_b.l (-(p_a.l + p_b.l))
    ha hb hk h1.1 h1.2.1 h1.2.2
  have hB := cylTripleBessel_neg_third_of_nondegenerate p_c.l p_d.l (-(p_c.l + p_d.l))
    hc hd hk h2.1 h2.2.1 h2.2.2
  rw [neg_neg] at hA hB
  rw [hA, hB]
  have hcancel : (-1 : ℝ) ^ (-(p_a.l + p_b.l)) * (-1 : ℝ) ^ (-(p_c.l + p_d.l)) = 1 := by
    rw [← zpow_add₀ (by norm_num), show -(p_a.l + p_b.l) + -(p_c.l + p_d.l) = 0 by omega,
      zpow_zero]
  linear_combination (cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k *
    cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k) * hcancel

private lemma braidedC4WithoutInternalSignIntegral_eq_sign_mul (m eps : ℝ)
    {p_a p_b p_c p_d : CylMomentum} (hl : p_a.l + p_b.l + p_c.l + p_d.l = 0)
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α) :
    braidedC4WithoutInternalSignIntegral m eps p_a p_b p_c p_d =
      (-1 : ℂ) ^ (p_a.l + p_b.l) * braidedC4ChannelIntegral m eps p_a p_b p_c p_d := by
  let S : Set ℝ := {p_a.α + p_b.α, |p_a.α - p_b.α|, p_c.α + p_d.α, |p_c.α - p_d.α|}
  have hS : volume S = 0 :=
    ((((Set.finite_singleton |p_c.α - p_d.α|).insert (p_c.α + p_d.α)).insert
      |p_a.α - p_b.α|).insert (p_a.α + p_b.α)).measure_zero volume
  have hae : braidedC4WithoutInternalSignIntegrand m eps p_a p_b p_c p_d =ᵐ[
        volume.restrict (Ioi (0 : ℝ))]
      fun α_k ↦ (-1 : ℂ) ^ (p_a.l + p_b.l) *
        braidedC4ChannelIntegrand m eps p_a p_b p_c p_d α_k := by
    have hmem : ∀ᵐ α_k ∂(volume.restrict (Ioi (0 : ℝ))),
        α_k ∈ Ioi (0 : ℝ) ∧ α_k ∉ S := by
      refine (ae_restrict_mem measurableSet_Ioi).and ?_
      rw [ae_iff, Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
      exact measure_mono_null (fun _ hx ↦ not_not.mp hx.1) hS
    filter_upwards [hmem] with α_k ⟨hkpos, hnot⟩
    have hn1 : α_k ≠ p_a.α + p_b.α := fun h ↦ hnot (Or.inl h)
    have hn2 : α_k ≠ |p_a.α - p_b.α| := fun h ↦ hnot (Or.inr (Or.inl h))
    have hn3 : α_k ≠ p_c.α + p_d.α := fun h ↦ hnot (Or.inr (Or.inr (Or.inl h)))
    have hn4 : α_k ≠ |p_c.α - p_d.α| := fun h ↦ hnot (Or.inr (Or.inr (Or.inr h)))
    have hnd1 : p_a.α + p_b.α ≠ α_k ∧ p_a.α + α_k ≠ p_b.α ∧ p_b.α + α_k ≠ p_a.α := by
      refine ⟨hn1.symm, fun h ↦ hn2 ?_, fun h ↦ hn2 ?_⟩
      · rw [show p_a.α - p_b.α = -α_k by linarith, abs_neg, abs_of_pos hkpos]
      · rw [show p_a.α - p_b.α = α_k by linarith, abs_of_pos hkpos]
    have hnd2 : p_c.α + p_d.α ≠ α_k ∧ p_c.α + α_k ≠ p_d.α ∧ p_d.α + α_k ≠ p_c.α := by
      refine ⟨hn3.symm, fun h ↦ hn4 ?_, fun h ↦ hn4 ?_⟩
      · rw [show p_c.α - p_d.α = -α_k by linarith, abs_neg, abs_of_pos hkpos]
      · rw [show p_c.α - p_d.α = α_k by linarith, abs_of_pos hkpos]
    have hpair := cylTripleBessel_pair_wrongIdx_eq p_a p_b p_c p_d hl ha hb hc hd hkpos hnd1 hnd2
    have hpairC := congrArg (fun x : ℝ ↦ (x : ℂ)) hpair
    simp only [Complex.ofReal_mul] at hpairC
    have hinv : (-1 : ℂ) ^ (p_a.l + p_b.l) * (-1 : ℂ) ^ (p_a.l + p_b.l) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
    rw [braidedC4WithoutInternalSignIntegrand, braidedC4ChannelIntegrand_def]
    calc (α_k : ℂ) * ((cylTripleBessel p_a.l p_b.l (p_a.l + p_b.l) p_a.α p_b.α α_k : ℝ) : ℂ) *
          ((cylTripleBessel p_c.l p_d.l (p_c.l + p_d.l) p_c.α p_d.α α_k : ℝ) : ℂ) *
          (braidedC4PropDenom m eps p_a p_b α_k)⁻¹
        = (α_k : ℂ) * (((cylTripleBessel p_a.l p_b.l (p_a.l + p_b.l) p_a.α p_b.α α_k : ℝ) : ℂ) *
            ((cylTripleBessel p_c.l p_d.l (p_c.l + p_d.l) p_c.α p_d.α α_k : ℝ) : ℂ)) *
            (braidedC4PropDenom m eps p_a p_b α_k)⁻¹ := by ring
      _ = (α_k : ℂ) * (((cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k : ℝ) : ℂ) *
            ((cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k : ℝ) : ℂ)) *
            (braidedC4PropDenom m eps p_a p_b α_k)⁻¹ := by rw [hpairC]
      _ = (-1 : ℂ) ^ (p_a.l + p_b.l) * ((α_k : ℂ) * ((-1 : ℂ) ^ (p_a.l + p_b.l)) *
            ((cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k : ℝ) : ℂ) *
            ((cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k : ℝ) : ℂ) *
            (braidedC4PropDenom m eps p_a p_b α_k)⁻¹) := by
          linear_combination ((α_k : ℂ) *
            ((cylTripleBessel p_a.l p_b.l (-(p_a.l + p_b.l)) p_a.α p_b.α α_k : ℝ) : ℂ) *
            ((cylTripleBessel p_c.l p_d.l (-(p_c.l + p_d.l)) p_c.α p_d.α α_k : ℝ) : ℂ) *
            (braidedC4PropDenom m eps p_a p_b α_k)⁻¹) * (-hinv)
  rw [braidedC4WithoutInternalSignIntegral, braidedC4ChannelIntegral_def,
    integral_congr_ae hae, integral_const_mul]

private lemma braidedC4ChannelIntegral_im_pos_of_radial_pos (m : ℝ) {eps : ℝ} (heps : 0 < eps)
    {p_a p_b p_c p_d : CylMomentum}
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α)
    (hlo : |p_a.α - p_b.α| ≠ |p_c.α - p_d.α|)
    (hhi : p_a.α + p_b.α ≠ p_c.α + p_d.α)
    (hLU : max |p_a.α - p_b.α| |p_c.α - p_d.α| < min (p_a.α + p_b.α) (p_c.α + p_d.α))
    (hpos : ∀ r ∈ Ioo (max |p_a.α - p_b.α| |p_c.α - p_d.α|)
        (min (p_a.α + p_b.α) (p_c.α + p_d.α)),
      0 < braidedC4RadialFactor p_a p_b p_c p_d r) :
    0 < (braidedC4ChannelIntegral m eps p_a p_b p_c p_d).im := by
  set L := max |p_a.α - p_b.α| |p_c.α - p_d.α|
  set U := min (p_a.α + p_b.α) (p_c.α + p_d.α)
  have hint : IntegrableOn (braidedC4ChannelIntegrand m eps p_a p_b p_c p_d)
      (Ioi (0 : ℝ)) volume :=
    integrableOn_braidedC4ChannelIntegrand_Ioi m heps p_a p_b p_c p_d ha hb hc hd hlo hhi
  rw [braidedC4ChannelIntegral_def, ← Complex.imCLM_apply,
    ← Complex.imCLM.integral_comp_comm hint]
  have heq_Ioo : (∫ r in Ioi (0 : ℝ),
        Complex.imCLM (braidedC4ChannelIntegrand m eps p_a p_b p_c p_d r)) =
      ∫ r in Ioo L U,
        Complex.imCLM (braidedC4ChannelIntegrand m eps p_a p_b p_c p_d r) := by
    refine setIntegral_Ioi_eq_Ioo_of_not_mem_zero (le_trans (abs_nonneg _) (le_max_left _ _))
      hLU fun r hr0 hout ↦ ?_
    rw [Complex.imCLM_apply, braidedC4ChannelIntegrand_eq_zero_of_not_mem m eps ha hb hc hd hr0
      hout, Complex.zero_im]
  rw [heq_Ioo]
  refine setIntegral_Ioo_pos_of_pos hLU ((Complex.imCLM.integrable_comp
    (hint.mono_set (fun _ hr ↦ lt_of_le_of_lt (le_trans (abs_nonneg _) (le_max_left _ _))
      hr.1)))) fun r hr ↦ ?_
  rw [Complex.imCLM_apply, braidedC4ChannelIntegrand_eq_radialFactor, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, braidedC4PropDenom_inv_im]
  exact mul_pos (hpos r hr) (div_pos heps (by positivity))

/-- **Erratum 6 (`\label{DDSDSbraided}` L820–822)**:
1. Vertex-index error: `l_a + l_b + (l_a + l_b) = 2 * (l_a + l_b) ≠ 0` whenever `l_a + l_b ≠ 0`,
   flipping the equilateral witness `cylTripleBessel 1 0 1 1 1 1 = 1 / (π √3) ≠ -1 / (π √3)`.
2. Integrated 3-channel amplitude witness: for `(α₁, α₂, α₃, α₄) = (1, 10, 1/2, 9)` and
   `l = (1, 0, 0, -1)` (with `m = 10`, `eps = 1`, `E = 0`, `kz = 0`), the omitted internal sign
   `(-1)^(l_a + l_b)` leaves the `u`-channel unchanged while negating both `s`- and `t`-channels,
   so the true `braidedC4Amplitude` strictly differs from `braidedC4WithoutInternalSignAmplitude`
   whenever `g ≠ 0` and `hbar ≠ 0`. -/
theorem erratum_braidedC4_internal_sign_ne (lam : ℝ) {g : ℝ} (hg : g ≠ 0)
    {hbar : ℂ} (hhbar : hbar ≠ 0) :
    (∀ l_a l_b : ℤ, l_a + l_b ≠ 0 → l_a + l_b + (l_a + l_b) = 2 * (l_a + l_b) ∧
      l_a + l_b + (l_a + l_b) ≠ 0) ∧
    cylTripleBessel 1 0 1 1 1 1 ≠ cylTripleBessel 1 0 (-1) 1 1 1 ∧
    ∃ (p : Fin 4 → CylMomentum),
      (∑ i : Fin 4, (p i).E = 0) ∧ (∑ i : Fin 4, (p i).kz = 0) ∧ (∑ i : Fin 4, (p i).l = 0) ∧
      braidedC4Amplitude lam g 10 1 zero_lt_one hbar p ≠
        braidedC4WithoutInternalSignAmplitude lam g 10 1 zero_lt_one hbar p := by
  have hidx : ∀ l_a l_b : ℤ, l_a + l_b ≠ 0 → l_a + l_b + (l_a + l_b) = 2 * (l_a + l_b) ∧
      l_a + l_b + (l_a + l_b) ≠ 0 := fun l_a l_b h ↦ ⟨by omega, by omega⟩
  have heq_bes : cylTripleBessel 1 0 1 1 1 1 ≠ cylTripleBessel 1 0 (-1) 1 1 1 := by
    have hflip := cylTripleBessel_neg_third_of_nondegenerate 1 0 (-1) zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    rw [neg_neg, zpow_neg_one, inv_neg, inv_one] at hflip
    rw [show cylTripleBessel 1 0 (-1) 1 1 1 = -(1 / (Real.pi * Real.sqrt 3)) by
      simpa [cylTripleBessel_def] using Real.tripleBesselIntegral_equilateral_one_zero_neg_one]
      at hflip ⊢
    intro heq
    rw [heq] at hflip
    have hflip' : -(1 / (Real.pi * Real.sqrt 3) : ℝ) = 1 / (Real.pi * Real.sqrt 3) := by
      linear_combination hflip
    have hnz : (1 / (Real.pi * Real.sqrt 3) : ℝ) ≠ 0 :=
      one_div_ne_zero (mul_ne_zero Real.pi_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne')
    exact hnz (by linarith)
  let p : Fin 4 → CylMomentum :=
    ![⟨0, 1, 1, 0⟩, ⟨0, 10, 0, 0⟩, ⟨0, 1 / 2, 0, 0⟩, ⟨0, 9, -1, 0⟩]
  have hs_pos : 0 < (braidedC4ChannelIntegral 10 1 (p 0) (p 1) (p 2) (p 3)).im := by
    refine braidedC4ChannelIntegral_im_pos_of_radial_pos 10 zero_lt_one
      (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
      (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) fun r hr ↦ ?_
    have hr' : 9 < r ∧ r < 19 / 2 := by
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
      norm_num at hr
      exact ⟨hr.1.1, hr.2.2⟩
    have hb1 : 0 < cylTripleBessel 1 0 (-1) 1 10 r := by
      rw [cylTripleBessel_eq_of_Ioo (by omega) (by norm_num) (by norm_num)
        (by norm_num [abs_of_neg]; linarith) (by linarith)]
      have hc2 : (1 ^ 2 + r ^ 2 - 10 ^ 2) / (2 * 1 * r) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) (by linarith)
      have hcos_neg : Real.cos (Real.arccos ((1 ^ 2 + r ^ 2 - 10 ^ 2) / (2 * 1 * r))) < 0 := by
        rw [Real.cos_arccos]
        · exact hc2
        · have hb := (triCos_bounds (a := 1) (b := 10) (r := r) (by norm_num) (by norm_num)
            (by norm_num [abs_of_neg]; linarith) (by linarith)).2.1
          exact hb.1.le
        · exact hc2.le.trans zero_le_one
      have hΔ := triHeronSq_pos (a := 1) (b := 10) (r := r) (by norm_num) (by norm_num)
        (by norm_num [abs_of_neg]; linarith) (by linarith)
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero, zpow_neg_one, inv_neg,
        inv_one, neg_mul]
      exact div_pos (neg_pos.mpr hcos_neg) (mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.mpr hΔ))
    have hb2 : cylTripleBessel 0 (-1) 1 (1 / 2) 9 r < 0 := by
      rw [cylTripleBessel_eq_of_Ioo (by omega) (by norm_num) (by norm_num)
        (by norm_num [abs_of_neg]; linarith) (by linarith)]
      have hc1 : 0 < (9 ^ 2 + r ^ 2 - (1 / 2) ^ 2) / (2 * 9 * r) :=
        div_pos (by nlinarith) (by linarith)
      have hcos_pos : 0 < Real.cos (Real.arccos ((9 ^ 2 + r ^ 2 - (1 / 2) ^ 2) / (2 * 9 * r))) := by
        rw [Real.cos_arccos]
        · exact hc1
        · exact (by norm_num : (-1 : ℝ) ≤ 0).trans hc1.le
        · have hb := (triCos_bounds (a := 1 / 2) (b := 9) (r := r) (by norm_num) (by norm_num)
            (by norm_num [abs_of_neg]; linarith) (by linarith)).1
          exact hb.2.le
      have hΔ := triHeronSq_pos (a := 1 / 2) (b := 9) (r := r) (by norm_num) (by norm_num)
        (by norm_num [abs_of_neg]; linarith) (by linarith)
      simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, zero_sub,
        Real.cos_neg, zpow_one, one_mul]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hcos_pos)
        (mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.mpr hΔ))
    rw [braidedC4RadialFactor_def]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.add_zero, zpow_one]
    have h9 : (0 : ℝ) < r := by linarith
    nlinarith [mul_neg_of_pos_of_neg hb1 hb2]
  have ht_pos : 0 < (braidedC4ChannelIntegral 10 1 (p 0) (p 2) (p 1) (p 3)).im := by
    refine braidedC4ChannelIntegral_im_pos_of_radial_pos 10 zero_lt_one
      (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
      (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) fun r hr ↦ ?_
    have hr' : 1 < r ∧ r < 3 / 2 := by
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
      norm_num at hr
      exact ⟨hr.1.2, hr.2.1⟩
    have hb1 : cylTripleBessel 1 0 (-1) 1 (1 / 2) r < 0 := by
      rw [cylTripleBessel_eq_of_Ioo (by omega) (by norm_num) (by norm_num)
        (by norm_num [abs_of_pos]; linarith) (by linarith)]
      have hc2 : 0 < (1 ^ 2 + r ^ 2 - (1 / 2) ^ 2) / (2 * 1 * r) :=
        div_pos (by nlinarith) (by linarith)
      have hcos_pos : 0 < Real.cos (Real.arccos ((1 ^ 2 + r ^ 2 - (1 / 2) ^ 2) / (2 * 1 * r))) := by
        rw [Real.cos_arccos]
        · exact hc2
        · exact (by norm_num : (-1 : ℝ) ≤ 0).trans hc2.le
        · have hb := (triCos_bounds (a := 1) (b := 1 / 2) (r := r) (by norm_num) (by norm_num)
            (by norm_num [abs_of_pos]; linarith) (by linarith)).2.1
          exact hb.2.le
      have hΔ := triHeronSq_pos (a := 1) (b := 1 / 2) (r := r) (by norm_num) (by norm_num)
        (by norm_num [abs_of_pos]; linarith) (by linarith)
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, sub_zero, zpow_neg_one, inv_neg,
        inv_one, neg_mul]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hcos_pos)
        (mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.mpr hΔ))
    have hb2 : 0 < cylTripleBessel 0 (-1) 1 10 9 r := by
      rw [cylTripleBessel_eq_of_Ioo (by omega) (by norm_num) (by norm_num)
        (by norm_num [abs_of_pos]; linarith) (by linarith)]
      have hc1 : (9 ^ 2 + r ^ 2 - 10 ^ 2) / (2 * 9 * r) < 0 :=
        div_neg_of_neg_of_pos (by nlinarith) (by linarith)
      have hcos_neg : Real.cos (Real.arccos ((9 ^ 2 + r ^ 2 - 10 ^ 2) / (2 * 9 * r))) < 0 := by
        rw [Real.cos_arccos]
        · exact hc1
        · have hb := (triCos_bounds (a := 10) (b := 9) (r := r) (by norm_num) (by norm_num)
            (by norm_num [abs_of_pos]; linarith) (by linarith)).1
          exact hb.1.le
        · exact hc1.le.trans zero_le_one
      have hΔ := triHeronSq_pos (a := 10) (b := 9) (r := r) (by norm_num) (by norm_num)
        (by norm_num [abs_of_pos]; linarith) (by linarith)
      simp only [Int.cast_zero, zero_mul, Int.cast_neg, Int.cast_one, neg_mul, zero_sub,
        Real.cos_neg, zpow_one, one_mul]
      exact div_pos (neg_pos.mpr hcos_neg) (mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos.mpr hΔ))
    rw [braidedC4RadialFactor_def]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.add_zero, zpow_one]
    have h1 : (0 : ℝ) < r := by linarith
    nlinarith [mul_neg_of_neg_of_pos hb1 hb2]
  refine ⟨hidx, heq_bes, p, by simp [p, Fin.sum_univ_four], by simp [p, Fin.sum_univ_four],
    by simp [p, Fin.sum_univ_four], fun heq ↦ ?_⟩
  have hl_sum : ∑ i : Fin 4, (p i).l = 0 := by simp [p, Fin.sum_univ_four]
  rw [braidedC4Amplitude_of_sum_zero _ _ _ _ _ _ hl_sum,
    braidedC4WithoutInternalSignAmplitude, ite_eq_left_iff.mpr fun h ↦ absurd hl_sum h] at heq
  have hpref_ne : (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      (∏ i : Fin 4, cylFeynmanProp 10 1 zero_lt_one (p i)) *
      Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 3 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hhbar))
      (pow_ne_zero 2 (div_ne_zero (Complex.ofReal_ne_zero.mpr hg) (by norm_num))))
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ cylFeynmanProp_ne_zero 10 1 zero_lt_one (p i)))
      (Complex.exp_ne_zero _)
  have hsum_eq := mul_left_cancel₀ hpref_ne heq
  have hp0l : (p 0).l = 1 := rfl
  have hp1l : (p 1).l = 0 := rfl
  have hp2l : (p 2).l = 0 := rfl
  have hp3l : (p 3).l = -1 := rfl
  have hs_w := braidedC4WithoutInternalSignIntegral_eq_sign_mul 10 1 (p_a := p 0) (p_b := p 1)
    (p_c := p 2) (p_d := p 3) (by simp [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p])
  have ht_w := braidedC4WithoutInternalSignIntegral_eq_sign_mul 10 1 (p_a := p 0) (p_b := p 2)
    (p_c := p 1) (p_d := p 3) (by simp [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p])
  have hu_w := braidedC4WithoutInternalSignIntegral_eq_sign_mul 10 1 (p_a := p 0) (p_b := p 3)
    (p_c := p 1) (p_d := p 2) (by simp [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p])
  simp only [hp0l, hp1l, hp2l, hp3l, add_zero, add_neg_cancel, zpow_one, zpow_zero,
    one_mul, neg_one_mul] at hs_w ht_w hu_w
  rw [hs_w, ht_w, hu_w] at hsum_eq
  have him_zero : ((braidedC4ChannelIntegral 10 1 (p 0) (p 1) (p 2) (p 3) +
      braidedC4ChannelIntegral 10 1 (p 0) (p 2) (p 1) (p 3))).im = 0 := by
    have h2 : (2 : ℂ) * (braidedC4ChannelIntegral 10 1 (p 0) (p 1) (p 2) (p 3) +
        braidedC4ChannelIntegral 10 1 (p 0) (p 2) (p 1) (p 3)) = 0 := by
      linear_combination hsum_eq
    have hz : braidedC4ChannelIntegral 10 1 (p 0) (p 1) (p 2) (p 3) +
        braidedC4ChannelIntegral 10 1 (p 0) (p 2) (p 1) (p 3) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by norm_num)
    simp [hz]
  rw [Complex.add_im] at him_zero
  linarith

private lemma braidedC4PaperIntegral_im_zero_re_pos (p_a p_b p_c p_d : CylMomentum)
    (hl : p_a.l = 0 ∧ p_b.l = 0 ∧ p_c.l = 0 ∧ p_d.l = 0)
    (hE0 : p_a.E + p_b.E = 0) (hkz0 : p_a.kz + p_b.kz = 0)
    (ha : 0 < p_a.α) (hb : 0 < p_b.α) (hc : 0 < p_c.α) (hd : 0 < p_d.α)
    (hlo : |p_a.α - p_b.α| ≠ |p_c.α - p_d.α|)
    (hhi : p_a.α + p_b.α ≠ p_c.α + p_d.α)
    (hLU : max |p_a.α - p_b.α| |p_c.α - p_d.α| < min (p_a.α + p_b.α) (p_c.α + p_d.α))
    (hU10 : min (p_a.α + p_b.α) (p_c.α + p_d.α) ≤ 2) :
    (braidedC4PaperIntegral 10 p_a p_b p_c p_d).im = 0 ∧
      0 < (braidedC4PaperIntegral 10 p_a p_b p_c p_d).re := by
  set L := max |p_a.α - p_b.α| |p_c.α - p_d.α|
  set U := min (p_a.α + p_b.α) (p_c.α + p_d.α)
  have hintR := integrableOn_braidedC4RadialFactor_Ioi p_a p_b p_c p_d ha hb hc hd hlo hhi
  have hL0 : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
  have hreal_fun : ∀ α_k : ℝ, braidedC4PaperIntegrand 10 p_a p_b p_c p_d α_k =
      ((braidedC4RadialFactor p_a p_b p_c p_d α_k / (100 - α_k ^ 2) : ℝ) : ℂ) := by
    intro α_k
    rw [braidedC4PaperIntegrand, braidedC4RadialFactor_def, braidedC4PaperDenom_def,
      hl.1, hl.2.1, hl.2.2.1, hl.2.2.2, hE0, hkz0]
    norm_num; ring
  have hden_ge : ∀ α_k ∈ Ioo L U, (96 : ℝ) ≤ 100 - α_k ^ 2 := fun α_k hα ↦ by
    have h0 : 0 ≤ α_k := le_trans hL0 hα.1.le
    have h2 : α_k ≤ 2 := hα.2.le.trans hU10
    nlinarith
  have hreal_int : IntegrableOn
      (fun α_k : ℝ ↦ braidedC4RadialFactor p_a p_b p_c p_d α_k / (100 - α_k ^ 2))
      (Ioo L U) volume := by
    have hIoo : IntegrableOn (braidedC4RadialFactor p_a p_b p_c p_d) (Ioo L U) volume :=
      hintR.mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hL0))
    refine (hIoo.norm.const_mul (1 / 96 : ℝ)).mono' ?_ ?_
    · exact (hIoo.aestronglyMeasurable.mul
        (((continuous_const.sub (continuous_pow 2)).continuousOn.inv₀ fun x hx ↦
          ne_of_gt (show (0 : ℝ) < 100 - x ^ 2 by
            linarith [hden_ge x hx])).aestronglyMeasurable measurableSet_Ioo)).congr
        (Filter.Eventually.of_forall fun α_k ↦ (div_eq_mul_inv _ _).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with α_k hα
      have hd96 := hden_ge α_k hα
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 100 - α_k ^ 2 by linarith)]
      calc |braidedC4RadialFactor p_a p_b p_c p_d α_k| / (100 - α_k ^ 2)
          ≤ |braidedC4RadialFactor p_a p_b p_c p_d α_k| / 96 :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hd96
        _ = (1 / 96 : ℝ) * ‖braidedC4RadialFactor p_a p_b p_c p_d α_k‖ := by
            rw [Real.norm_eq_abs]; ring
  have hIoi_eq : braidedC4PaperIntegral 10 p_a p_b p_c p_d =
      ((∫ α_k in Ioo L U,
        braidedC4RadialFactor p_a p_b p_c p_d α_k / (100 - α_k ^ 2) : ℝ) : ℂ) := by
    rw [braidedC4PaperIntegral]
    have hzero : ∀ α_k : ℝ, 0 < α_k → (α_k < L ∨ U < α_k) →
        braidedC4PaperIntegrand 10 p_a p_b p_c p_d α_k = 0 := fun α_k hpos hout ↦ by
      rw [hreal_fun, show braidedC4RadialFactor p_a p_b p_c p_d α_k = 0 from by
        have := braidedC4RadialFactor_eq_zero_of_not_mem ha hb hc hd hpos hout
        simpa [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2] using this, zero_div, Complex.ofReal_zero]
    rw [setIntegral_Ioi_eq_Ioo_of_not_mem_zero hL0 hLU hzero]
    simp_rw [hreal_fun, ← Complex.ofRealCLM_apply]
    exact Complex.ofRealCLM.integral_comp_comm hreal_int
  rw [hIoi_eq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, setIntegral_Ioo_pos_of_pos hLU hreal_int fun r hr ↦ ?_⟩
  have h1 : 0 < cylTripleBessel 0 0 0 p_a.α p_b.α r := cylTripleBessel_zero_pos_of_Ioo ha hb
    ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
  have h2 : 0 < cylTripleBessel 0 0 0 p_c.α p_d.α r := cylTripleBessel_zero_pos_of_Ioo hc hd
    ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
  have hrpos : 0 < r := lt_of_le_of_lt hL0 hr.1
  have hrad_pos : 0 < braidedC4RadialFactor p_a p_b p_c p_d r := by
    rw [braidedC4RadialFactor_def, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]
    norm_num
    exact mul_pos (mul_pos hrpos h1) h2
  exact div_pos hrad_pos (by linarith [hden_ge r hr])

/-- **Erratum 7 (`\label{DDSDSbraided}` L820–822)**:
1. The paper's denominator `(E_a + E_b)^2 + (p_az + p_bz)^2 - α_k^2 + m^2` differs from
   `braidedC4PropDenom` whenever `0 < eps` (or `eps = 0` and `p_a.kz + p_b.kz ≠ 0 ∨ m ≠ 0`).
2. Inside the physical region `(E_a + E_b)^2 - (p_az + p_bz)^2 - m^2 > 0`, the true massless
   real part hits a pole at `α_k = √2` (`E_a + E_b = 2, p_az + p_bz = 1, m = 1`) where the
   paper's denominator is `+4 ≠ 0`.
3. Full integrated 3-channel witness at `l = (0, 0, 0, 0)`, `(α₁, α₂, α₃, α₄) = (1, 1, 1, 3/2)`,
   `E = 0`, `kz = 0`, `m = 10`, `0 < eps`: the paper's 3-channel radial integral is purely real
   and strictly positive (`Im = 0`, `Re > 0`), whereas the true Feynman-propagator 3-channel
   integral has `Im > 0` (and `Re < 0`), so `braidedC4Amplitude ≠ braidedC4PaperAmplitude` for
   all `lam`, `0 < eps`, `g ≠ 0`, `hbar ≠ 0`. -/
theorem erratum_braidedC4_denom_ne (lam : ℝ) {g eps : ℝ} (heps : 0 < eps) (hg : g ≠ 0)
    {hbar : ℂ} (hhbar : hbar ≠ 0) :
    (∀ m p_a p_b α_k, braidedC4PropDenom m eps p_a p_b α_k ≠
      braidedC4PaperDenom m p_a p_b α_k) ∧
    (let p_a : CylMomentum := ⟨1, 1, 0, 1⟩
     let p_b : CylMomentum := ⟨1, 1, 0, 0⟩
     ((p_a.E + p_b.E) ^ 2 - (p_a.kz + p_b.kz) ^ 2 - (Real.sqrt 2) ^ 2 - 1 ^ 2 = 0) ∧
     braidedC4PaperDenom 1 p_a p_b (Real.sqrt 2) = (4 : ℂ) ∧
     braidedC4PaperDenom 1 p_a p_b (Real.sqrt 2) ≠ 0) ∧
    (∃ (p : Fin 4 → CylMomentum),
      (∑ i : Fin 4, (p i).E = 0) ∧ (∑ i : Fin 4, (p i).kz = 0) ∧ (∑ i : Fin 4, (p i).l = 0) ∧
      (braidedC4PaperIntegral 10 (p 0) (p 1) (p 2) (p 3) +
        braidedC4PaperIntegral 10 (p 0) (p 2) (p 1) (p 3) +
        braidedC4PaperIntegral 10 (p 0) (p 3) (p 1) (p 2)).im = 0 ∧
      0 < (braidedC4PaperIntegral 10 (p 0) (p 1) (p 2) (p 3) +
        braidedC4PaperIntegral 10 (p 0) (p 2) (p 1) (p 3) +
        braidedC4PaperIntegral 10 (p 0) (p 3) (p 1) (p 2)).re ∧
      0 < (braidedC4ChannelIntegral 10 eps (p 0) (p 1) (p 2) (p 3) +
        braidedC4ChannelIntegral 10 eps (p 0) (p 2) (p 1) (p 3) +
        braidedC4ChannelIntegral 10 eps (p 0) (p 3) (p 1) (p 2)).im ∧
      braidedC4Amplitude lam g 10 eps heps hbar p ≠
        braidedC4PaperAmplitude lam g 10 eps heps hbar p) := by
  have h1 : ∀ m p_a p_b α_k, braidedC4PropDenom m eps p_a p_b α_k ≠
      braidedC4PaperDenom m p_a p_b α_k := fun m p_a p_b α_k h ↦ by
    have him := congrArg Complex.im h
    simp only [braidedC4PropDenom_im, braidedC4PaperDenom_def, Complex.ofReal_im] at him
    linarith
  have h2 : (let p_a : CylMomentum := ⟨1, 1, 0, 1⟩
     let p_b : CylMomentum := ⟨1, 1, 0, 0⟩
     ((p_a.E + p_b.E) ^ 2 - (p_a.kz + p_b.kz) ^ 2 - (Real.sqrt 2) ^ 2 - 1 ^ 2 = 0) ∧
     braidedC4PaperDenom 1 p_a p_b (Real.sqrt 2) = (4 : ℂ) ∧
     braidedC4PaperDenom 1 p_a p_b (Real.sqrt 2) ≠ 0) := by
    dsimp only
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine ⟨by norm_num [hsq], ?_, ?_⟩
    · rw [braidedC4PaperDenom_def]
      norm_num [hsq]
    · rw [braidedC4PaperDenom_def]
      norm_num [hsq]
  let p : Fin 4 → CylMomentum :=
    ![⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 3 / 2, 0, 0⟩]
  have h_paper_s := braidedC4PaperIntegral_im_zero_re_pos (p 0) (p 1) (p 2) (p 3)
    ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
  have h_paper_t := braidedC4PaperIntegral_im_zero_re_pos (p 0) (p 2) (p 1) (p 3)
    ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
  have h_paper_u := braidedC4PaperIntegral_im_zero_re_pos (p 0) (p 3) (p 1) (p 2)
    ⟨rfl, rfl, rfl, rfl⟩ (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
  have h_true_pos : ∀ a b c d : CylMomentum, a.l = 0 → b.l = 0 → c.l = 0 → d.l = 0 →
      0 < a.α → 0 < b.α → 0 < c.α → 0 < d.α →
      |a.α - b.α| ≠ |c.α - d.α| → a.α + b.α ≠ c.α + d.α →
      max |a.α - b.α| |c.α - d.α| < min (a.α + b.α) (c.α + d.α) →
      0 < (braidedC4ChannelIntegral 10 eps a b c d).im := by
    intro a b c d hla hlb hlc hld ha hb hc hd hlo hhi hLU
    refine braidedC4ChannelIntegral_im_pos_of_radial_pos 10 heps ha hb hc hd hlo hhi hLU
      fun r hr ↦ ?_
    have hrpos : 0 < r := lt_of_le_of_lt (le_trans (abs_nonneg _) (le_max_left _ _)) hr.1
    have h1 := cylTripleBessel_zero_pos_of_Ioo ha hb
      ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
    have h2 := cylTripleBessel_zero_pos_of_Ioo hc hd
      ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
    rw [braidedC4RadialFactor_def, hla, hlb, hlc, hld]; norm_num
    exact mul_pos (mul_pos hrpos h1) h2
  have h_true_s := h_true_pos (p 0) (p 1) (p 2) (p 3) rfl rfl rfl rfl (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p])
  have h_true_t := h_true_pos (p 0) (p 2) (p 1) (p 3) rfl rfl rfl rfl (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p])
  have h_true_u := h_true_pos (p 0) (p 3) (p 1) (p 2) rfl rfl rfl rfl (by norm_num [p])
    (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p]) (by norm_num [p])
    (by norm_num [p])
  have hp_im : (braidedC4PaperIntegral 10 (p 0) (p 1) (p 2) (p 3) +
      braidedC4PaperIntegral 10 (p 0) (p 2) (p 1) (p 3) +
      braidedC4PaperIntegral 10 (p 0) (p 3) (p 1) (p 2)).im = 0 := by
    simp [h_paper_s.1, h_paper_t.1, h_paper_u.1]
  have hp_re : 0 < (braidedC4PaperIntegral 10 (p 0) (p 1) (p 2) (p 3) +
      braidedC4PaperIntegral 10 (p 0) (p 2) (p 1) (p 3) +
      braidedC4PaperIntegral 10 (p 0) (p 3) (p 1) (p 2)).re := by
    simp only [Complex.add_re]
    linarith [h_paper_s.2, h_paper_t.2, h_paper_u.2]
  have ht_im : 0 < (braidedC4ChannelIntegral 10 eps (p 0) (p 1) (p 2) (p 3) +
      braidedC4ChannelIntegral 10 eps (p 0) (p 2) (p 1) (p 3) +
      braidedC4ChannelIntegral 10 eps (p 0) (p 3) (p 1) (p 2)).im := by
    simp only [Complex.add_im]
    linarith [h_true_s, h_true_t, h_true_u]
  refine ⟨h1, h2, p, by simp [p, Fin.sum_univ_four], by simp [p, Fin.sum_univ_four],
    by simp [p, Fin.sum_univ_four], hp_im, hp_re, ht_im, fun heq ↦ ?_⟩
  have hl_sum : ∑ i : Fin 4, (p i).l = 0 := by simp [p, Fin.sum_univ_four]
  rw [braidedC4Amplitude_of_sum_zero _ _ _ _ _ _ hl_sum,
    braidedC4PaperAmplitude, ite_eq_left_iff.mpr fun h ↦ absurd hl_sum h] at heq
  have hpref_ne : (-Complex.I * hbar) ^ 3 * (g / 6 : ℂ) ^ 2 * ((2 * Real.pi : ℝ) ^ 3 : ℂ) *
      (∏ i : Fin 4, cylFeynmanProp 10 eps heps (p i)) *
      Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 3 (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hhbar))
      (pow_ne_zero 2 (div_ne_zero (Complex.ofReal_ne_zero.mpr hg) (by norm_num))))
      (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ cylFeynmanProp_ne_zero 10 eps heps (p i)))
      (Complex.exp_ne_zero _)
  have him := congrArg Complex.im (mul_left_cancel₀ hpref_ne heq)
  linarith

/-- **Section 4 structural comparison (`L126`, `L903`)**:
1. In the standard plane-wave quantization, noncommutativity breaks internal-propagator
   coincidence (`minkSq (starAdd lam (-p₁) (-p₂)) ≠ minkSq (starAdd lam (-p₂) (-p₁))`), breaks
   literal single-class channel symmetry (`stdG4PaperChannelSmeared` under `ψ₁ ↔ ψ₂`), and
   reverses the transverse orientation `transverseDet p₃ p₄' = -transverseDet p₃ p₄` between the
   two diagram classes in each channel, requiring the full averaged `stdG4Smeared` for `S₄`
   invariance.
2. In the braided cylindrical quantization, all `24` contractions share one external phase
   `exp (-i * braidPhaseFin lam p)` and `braidedC4Amplitude` transforms covariantly across the
   entire symmetric group `Equiv.Perm (Fin 4)` under total momentum conservation. -/
theorem braided_vs_std_four_point_structure {g : ℝ} (hg : g ≠ 0) (m : ℝ) {eps : ℝ}
    (heps : 0 < eps) {hbar : ℂ} (hhbar : hbar ≠ 0) :
    (∃ (lam : ℝ) (p₁ p₂ : Minkowski4),
      minkSq (starAdd lam (-p₁) (-p₂)) ≠ minkSq (starAdd lam (-p₂) (-p₁))) ∧
    (∀ {lam : ℝ}, lam ≠ 0 → ∃ ψ₁ ψ₂ ψ₃ ψ₄ : 𝓢(Minkowski4, ℂ),
      stdG4PaperChannelSmeared lam g m eps heps hbar ψ₁ ψ₂ ψ₃ ψ₄ ≠
        stdG4PaperChannelSmeared lam g m eps heps hbar ψ₂ ψ₁ ψ₃ ψ₄) ∧
    (∀ (lam : ℝ) (ψ : Fin 4 → 𝓢(Minkowski4, ℂ)) (σ : Equiv.Perm (Fin 4)),
      stdG4Smeared lam g m eps heps hbar (ψ (σ 0)) (ψ (σ 1)) (ψ (σ 2)) (ψ (σ 3)) =
        stdG4Smeared lam g m eps heps hbar (ψ 0) (ψ 1) (ψ 2) (ψ 3)) ∧
    (∀ (lam E₁ p₁z E₂ p₂z : ℝ) {p₃ p₄ p₄' : Minkowski4},
      starAdd lam (starAdd lam (starAdd lam (-p₄) (-p₃)) (-axialMomentum E₂ p₂z))
        (-axialMomentum E₁ p₁z) = 0 →
      starAdd lam (starAdd lam (starAdd lam (-p₃) (-p₄')) (-axialMomentum E₂ p₂z))
        (-axialMomentum E₁ p₁z) = 0 →
      transverseDet p₃ p₄' = -transverseDet p₃ p₄) ∧
    (∀ (lam : ℝ) {p : Fin 4 → CylMomentum},
      (∑ i : Fin 4, (p i).E = 0) → (∑ i : Fin 4, (p i).kz = 0) →
      (∑ i : Fin 4, (p i).l = 0) →
      (braidedHPT4ChannelPhases lam p =
        (Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)),
         Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)),
         Complex.exp (-Complex.I * (braidPhaseFin lam p : ℂ)))) ∧
      (∀ σ : Equiv.Perm (Fin 4),
        braidedC4Amplitude lam g m eps heps hbar p =
          braidPermPhase lam p σ * braidedC4Amplitude lam g m eps heps hbar (p ∘ σ))) := by
  refine ⟨minkSq_starAdd_noncomm_witness, fun hlam ↦ ?_,
    fun lam ψ σ ↦ stdG4Smeared_perm lam g m eps heps hbar ψ σ, ?_, ?_⟩
  · obtain ⟨ψ₁, ψ₂, ψ₃, ψ₄, hne, _⟩ :=
      (erratum_stdG4_channel_and_prop_ne hlam hg heps hhbar).2
    exact ⟨ψ₁, ψ₂, ψ₃, ψ₄, hne⟩
  · intro lam E₁ p₁z E₂ p₂z p₃ p₄ p₄' h₁ h₂
    exact (axialRot_determinant_and_orientation lam E₁ p₁z E₂ p₂z h₁ h₂).2.2.1
  · intro lam p hE hkz hl
    exact ⟨braidedHPT4ChannelPhases_eq lam hkz hl,
      fun σ ↦ braidedC4Amplitude_braided_perm lam g m eps heps hbar hE hkz hl σ⟩

end Papers.arxiv_2604_28114

end
