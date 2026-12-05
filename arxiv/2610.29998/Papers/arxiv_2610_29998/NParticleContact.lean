module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Generalized
   Coordinate Bethe Ansatz and Quantum Integrability of the Time-Dependent Massive Thirring
   Model", arXiv:2610.29998 (v1), https://arxiv.org/abs/2610.29998v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29998.NParticleCBA

/-!
# N-Particle Coincidence Limits and Adjacent Contact Jump

Formalization of the adjacent two-particle coincidence limits and symmetric Bergknoff--Thacker
contact jump for the $N$-particle coordinate Bethe ansatz wavefunction in Section 4.2 of
Parameshwar R. Pasnoori, *Generalized Coordinate Bethe Ansatz and Quantum Integrability of the
Time-Dependent Massive Thirring Model* (`arXiv:2610.29998v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_29998.tendsto_nParticlePsi_nhdsWithin_Iio`: one-sided limit of
  `nParticlePsi` as $x_{P(k)} - x_{P(k+1)} \to 0^-$.
* `Papers.arxiv_2610_29998.tendsto_nParticlePsi_nhdsWithin_Ioi`: one-sided limit of
  `nParticlePsi` as $x_{P(k)} - x_{P(k+1)} \to 0^+$.
* `Papers.arxiv_2610_29998.nParticlePsi_contactJump`: proof that the adjacent exchange relation
  with $S_{\mu(g_0)}$ implies $-2\mathrm{i}(\Psi^+ - \Psi^-) + g_0(\Psi^+ + \Psi^-) = 0$.

## Source correspondence

Formalizes lines 1068--1073 of
`NewversionMT_JHEP.tex` (`arXiv:2610.29998v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29998

private lemma continuous_hatSpinor_x (m₀ κ β t : ℝ) (c : SpinorComp) :
    Continuous (fun x ↦ hatSpinor m₀ κ β x t c) := by
  cases c <;> simp only [hatSpinor_apply_R, hatSpinor_apply_L] <;> fun_prop

private lemma continuous_nParticleSectorTrace_update {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (P : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (i : Fin N) (t : ℝ) (a : Fin N → SpinorComp) :
    Continuous (fun r : ℝ ↦
      nParticleSectorTrace m₀ κ β A P (Function.update x i (x i + r)) t a) := by
  simp only [nParticleSectorTrace_def]
  have hterm : ∀ (σ : Equiv.Perm (Fin N)) (m : Fin N), Continuous (fun r : ℝ ↦
      hatSpinor m₀ κ (β m) (Function.update x i (x i + r) (σ m)) t (a (σ m))) := fun σ m ↦ by
    by_cases hm : σ m = i
    · simp only [hm, Function.update_self]
      exact (continuous_hatSpinor_x m₀ κ (β m) t (a i)).comp (continuous_const.add continuous_id)
    · simp only [Function.update_of_ne hm]; exact continuous_const
  fun_prop

private lemma strictMono_coinc_left {N : ℕ} {P : Equiv.Perm (Fin N)} {x : Fin N → ℝ}
    {k : Fin (N - 1)}
    (hx_lt : ∀ m : Fin (N - 1), m ≠ k →
      x (P ⟨m.1, by omega⟩) < x (P ⟨m.1 + 1, by omega⟩))
    (hx_eq : x (P ⟨k.1, by omega⟩) = x (P ⟨k.1 + 1, by omega⟩)) :
    ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Iio 0),
      StrictMono ((Function.update x (P ⟨k.1, by omega⟩) (x (P ⟨k.1, by omega⟩) + r)) ∘ P) := by
  let k₁ : Fin N := ⟨k.1, by omega⟩
  have hcomp : ∀ r : ℝ, ((Function.update x (P k₁) (x (P k₁) + r)) ∘ P) =
      Function.update (x ∘ P) k₁ (x (P k₁) + r) := fun r ↦ by
    ext m
    by_cases hm : m = k₁
    · subst hm; simp
    · simp [hm, P.injective.ne hm]
  have hfin : ∀ m : Fin (N - 1), ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Iio 0),
      (Function.update (x ∘ P) k₁ (x (P k₁) + r)) ⟨m.1, by omega⟩ <
        (Function.update (x ∘ P) k₁ (x (P k₁) + r)) ⟨m.1 + 1, by omega⟩ := by
    intro m
    let m₁ : Fin N := ⟨m.1, by omega⟩; let m₂ : Fin N := ⟨m.1 + 1, by omega⟩
    by_cases hmk : m = k
    · subst hmk
      have hm2ne : (⟨m.1 + 1, by omega⟩ : Fin N) ≠ k₁ :=
        Fin.ext_iff.not.mpr (by dsimp [k₁]; omega)
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [show (⟨m.1, by omega⟩ : Fin N) = k₁ from rfl, Function.update_self,
        Function.update_of_ne hm2ne]; dsimp [Function.comp_apply]; rw [← hx_eq]
      linarith [Set.mem_Iio.mp hr]
    · have hm1ne : m₁ ≠ k₁ := Fin.ext_iff.not.mpr fun h ↦ hmk (Fin.ext h)
      by_cases hm2 : m₂ = k₁
      · have hlt : x (P m₁) < x (P k₁) := by simpa [m₁, ← hm2, m₂] using hx_lt m hmk
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr hlt))] with r hr
        change Function.update (x ∘ P) k₁ (x (P k₁) + r) m₁ <
          Function.update (x ∘ P) k₁ (x (P k₁) + r) m₂
        rw [Function.update_of_ne hm1ne, hm2, Function.update_self]
        dsimp [Function.comp_apply]; linarith [Set.mem_Ioi.mp hr]
      · exact Filter.Eventually.of_forall fun r ↦ by
          rw [Function.update_of_ne hm1ne, Function.update_of_ne hm2]; exact hx_lt m hmk
  refine (Filter.eventually_all.mpr hfin).mono fun r hr ↦ ?_
  dsimp only [k₁] at hcomp
  rw [hcomp r, strictMono_fin_iff_lt_succ]
  exact hr

private lemma strictMono_coinc_right {N : ℕ} {P : Equiv.Perm (Fin N)} {x : Fin N → ℝ}
    {k : Fin (N - 1)}
    (hx_lt : ∀ m : Fin (N - 1), m ≠ k →
      x (P ⟨m.1, by omega⟩) < x (P ⟨m.1 + 1, by omega⟩))
    (hx_eq : x (P ⟨k.1, by omega⟩) = x (P ⟨k.1 + 1, by omega⟩)) :
    ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      StrictMono ((Function.update x (P (⟨k.1, by omega⟩ : Fin N))
        (x (P (⟨k.1, by omega⟩ : Fin N)) + r)) ∘
        (P * Equiv.swap (⟨k.1, by omega⟩ : Fin N) (⟨k.1 + 1, by omega⟩ : Fin N))) := by
  let k₁ : Fin N := ⟨k.1, by omega⟩; let k₂ : Fin N := ⟨k.1 + 1, by omega⟩
  have hk12 : k₁ ≠ k₂ := Fin.ext_iff.not.mpr (by dsimp [k₁, k₂]; omega)
  have hcomp : ∀ r : ℝ,
      ((Function.update x (P k₁) (x (P k₁) + r)) ∘ (P * Equiv.swap k₁ k₂)) =
        Function.update (x ∘ P) k₂ (x (P k₁) + r) := fun r ↦ by
    ext m; dsimp only [Function.comp_apply, Equiv.Perm.coe_mul]
    by_cases hm2 : m = k₂
    · subst hm2; simp [Equiv.swap_apply_right]
    · by_cases hm1 : m = k₁
      · subst hm1; rw [Equiv.swap_apply_left, Function.update_of_ne (P.injective.ne hk12.symm),
          Function.update_of_ne hk12, ← hx_eq]; rfl
      · rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2, Function.update_of_ne (P.injective.ne hm1),
          Function.update_of_ne hm2]; rfl
  have hfin : ∀ m : Fin (N - 1), ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (Function.update (x ∘ P) k₂ (x (P k₁) + r)) ⟨m.1, by omega⟩ <
        (Function.update (x ∘ P) k₂ (x (P k₁) + r)) ⟨m.1 + 1, by omega⟩ := by
    intro m
    let m₁ : Fin N := ⟨m.1, by omega⟩; let m₂ : Fin N := ⟨m.1 + 1, by omega⟩
    by_cases hmk : m = k
    · subst hmk
      have hm1ne : (⟨m.1, by omega⟩ : Fin N) ≠ k₂ :=
        Fin.ext_iff.not.mpr (by dsimp [k₂]; omega)
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [Function.update_of_ne hm1ne, show (⟨m.1 + 1, by omega⟩ : Fin N) = k₂ from rfl,
        Function.update_self]; dsimp [Function.comp_apply]; linarith [Set.mem_Ioi.mp hr]
    · have hm2ne : m₂ ≠ k₂ :=
        Fin.ext_iff.not.mpr fun h ↦ hmk (Fin.ext (by dsimp [m₂, k₂] at h; omega))
      by_cases hm1 : m₁ = k₂
      · have hlt : x (P k₂) < x (P m₂) := by simpa [m₂, ← hm1, m₁] using hx_lt m hmk
        have hpos : 0 < x (P m₂) - x (P k₁) := sub_pos.mpr (by rw [hx_eq]; exact hlt)
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hpos)] with r hr
        change Function.update (x ∘ P) k₂ (x (P k₁) + r) m₁ <
          Function.update (x ∘ P) k₂ (x (P k₁) + r) m₂
        rw [hm1, Function.update_self, Function.update_of_ne hm2ne]
        dsimp [Function.comp_apply]; linarith [Set.mem_Iio.mp hr]
      · exact Filter.Eventually.of_forall fun r ↦ by
          rw [Function.update_of_ne hm1, Function.update_of_ne hm2ne]; exact hx_lt m hmk
  refine (Filter.eventually_all.mpr hfin).mono fun r hr ↦ ?_
  dsimp only [k₁, k₂] at hcomp
  rw [hcomp r, strictMono_fin_iff_lt_succ]
  exact hr

/-- Left coincidence limit of `nParticlePsi` as $x_{P(k)} - x_{P(k+1)} \to 0^-$. -/
theorem tendsto_nParticlePsi_nhdsWithin_Iio {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (P : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) (k : Fin (N - 1))
    (hx_lt : ∀ m : Fin (N - 1), m ≠ k →
      x (P ⟨m.1, by omega⟩) < x (P ⟨m.1 + 1, by omega⟩))
    (hx_eq : x (P ⟨k.1, by omega⟩) = x (P ⟨k.1 + 1, by omega⟩)) :
    Filter.Tendsto
      (fun r ↦ nParticlePsi m₀ κ β A
        (Function.update x (P ⟨k.1, by omega⟩) (x (P ⟨k.1, by omega⟩) + r)) t a)
      (nhdsWithin 0 (Set.Iio 0))
      (nhds (nParticleSectorTrace m₀ κ β A P x t a)) := by
  let i := P ⟨k.1, by omega⟩
  have hcont := (continuous_nParticleSectorTrace_update m₀ κ β A P x i t a).tendsto 0
  rw [show Function.update x i (x i + 0) = x by simp] at hcont
  refine (hcont.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))).congr' ?_
  filter_upwards [strictMono_coinc_left hx_lt hx_eq] with r hr
  exact ((nParticlePsi_eq_sector m₀ κ β A hr t a).trans (nParticleSectorTrace_def ..).symm).symm

/-- Right coincidence limit of `nParticlePsi` as $x_{P(k)} - x_{P(k+1)} \to 0^+$. -/
theorem tendsto_nParticlePsi_nhdsWithin_Ioi {N : ℕ} (m₀ κ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (P : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) (k : Fin (N - 1))
    (hx_lt : ∀ m : Fin (N - 1), m ≠ k →
      x (P ⟨m.1, by omega⟩) < x (P ⟨m.1 + 1, by omega⟩))
    (hx_eq : x (P ⟨k.1, by omega⟩) = x (P ⟨k.1 + 1, by omega⟩)) :
    Filter.Tendsto
      (fun r ↦ nParticlePsi m₀ κ β A
        (Function.update x (P ⟨k.1, by omega⟩) (x (P ⟨k.1, by omega⟩) + r)) t a)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (nParticleSectorTrace m₀ κ β A
        (P * Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) x t a)) := by
  let i := P ⟨k.1, by omega⟩
  have hcont := (continuous_nParticleSectorTrace_update m₀ κ β A
    (P * Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) x i t a).tendsto 0
  rw [show Function.update x i (x i + 0) = x by simp] at hcont
  refine (hcont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).congr' ?_
  filter_upwards [strictMono_coinc_right hx_lt hx_eq] with r hr
  exact ((nParticlePsi_eq_sector m₀ κ β A hr t a).trans (nParticleSectorTrace_def ..).symm).symm

private lemma pair_contactJump (m₀ κ β₁ β₂ g₀ x t : ℝ) (A₁ : ℂ) :
    -2 * Complex.I *
        ((scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A₁ *
            (hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L) -
          A₁ * (hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L)) -
         (A₁ * (hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L) -
          scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A₁ *
            (hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L))) +
      (g₀ : ℂ) *
        ((scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A₁ *
            (hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L) -
          A₁ * (hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L)) +
         (A₁ * (hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L) -
          scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) * A₁ *
            (hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L))) = 0 := by
  let ph : ℂ := -Complex.I * Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
    Complex.exp ((κ : ℂ) * (t : ℂ) / 2) *
    Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) * (Real.cosh (β₁ - κ * x) : ℂ)) *
    Complex.exp (-(Complex.I / (κ : ℂ)) * (expMass m₀ κ t : ℂ) * (Real.cosh (β₂ - κ * x) : ℂ))
  have hX : hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L =
      ph * Complex.exp (((β₁ - β₂ : ℝ) : ℂ) / 2) := by
    rw [hatSpinor_apply_R, hatSpinor_apply_L,
      show Complex.exp (((β₁ - β₂ : ℝ) : ℂ) / 2) =
          Complex.exp (((β₁ : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
            Complex.exp (-((β₂ : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    dsimp only [ph]; ring
  have hY : hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L =
      ph * Complex.exp (-(((β₁ - β₂ : ℝ) : ℂ) / 2)) := by
    rw [hatSpinor_apply_R, hatSpinor_apply_L,
      show Complex.exp (-(((β₁ - β₂ : ℝ) : ℂ) / 2)) =
          Complex.exp (((β₂ : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) *
            Complex.exp (-((β₁ : ℂ) - (κ : ℂ) * (x : ℂ)) / 2) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    dsimp only [ph]; ring
  have hW : hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L -
      hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L =
      ph * (2 * (Real.sinh ((β₁ - β₂) / 2) : ℂ)) := by
    rw [hX, hY, ← mul_sub, Complex.ofReal_sinh, Complex.sinh]; push_cast; field_simp
  have hD : hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L +
      hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L =
      ph * (2 * (Real.cosh ((β₁ - β₂) / 2) : ℂ)) := by
    rw [hX, hY, ← mul_add, Complex.ofReal_cosh, Complex.cosh]; push_cast; field_simp
  let ch : ℝ := Real.cosh ((β₁ - β₂) / 2); let sh : ℝ := Real.sinh ((β₁ - β₂) / 2)
  have hch : (ch : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have h1 : 1 - Complex.I * ((-g₀ / 2 : ℝ) : ℂ) * ((sh / ch : ℝ) : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have h2 : 2 * Complex.I * (ch : ℂ) - (g₀ : ℂ) * (sh : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_one, zero_mul, add_zero,
      Complex.zero_im] at him
    linarith [Real.cosh_pos ((β₁ - β₂) / 2)]
  have hS : scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ) =
      (2 * Complex.I * (ch : ℂ) + (g₀ : ℂ) * (sh : ℂ)) /
        (2 * Complex.I * (ch : ℂ) - (g₀ : ℂ) * (sh : ℂ)) := by
    rw [scalarSMatrix_of_cot_real (muOfG0_pos g₀) (muOfG0_lt_pi g₀) (β₁ - β₂), real_cot_muOfG0]
    have htanh : Complex.tanh (((β₁ - β₂ : ℝ) : ℂ) / 2) = ((sh / ch : ℝ) : ℂ) := by
      rw [Complex.tanh_eq_sinh_div_cosh, Complex.ofReal_div, Complex.ofReal_sinh,
        Complex.ofReal_cosh]; push_cast; rfl
    rw [htanh]; symm; rw [div_eq_div_iff h2 h1]; push_cast
    field_simp [hch]; ring_nf; simp only [Complex.I_sq]; ring
  set X := hatSpinor m₀ κ β₁ x t .R * hatSpinor m₀ κ β₂ x t .L
  set Y := hatSpinor m₀ κ β₂ x t .R * hatSpinor m₀ κ β₁ x t .L
  set S := scalarSMatrix (muOfG0 g₀) ((β₁ - β₂ : ℝ) : ℂ)
  have halg : -2 * Complex.I * ((S * A₁ * X - A₁ * Y) - (A₁ * X - S * A₁ * Y)) +
      (g₀ : ℂ) * ((S * A₁ * X - A₁ * Y) + (A₁ * X - S * A₁ * Y)) =
      A₁ * (-2 * Complex.I * ((S - 1) * (X + Y)) + (g₀ : ℂ) * ((S + 1) * (X - Y))) := by ring
  rw [halg, hD, hW, hS]; field_simp [h2]; ring

/-- Adjacent two-particle contact jump in the $N$-particle CBA wavefunction:
when $A$ obeys the adjacent exchange relation with $S_{\mu(g_0)}$ and $x_{P(k)} = x_{P(k+1)}$
with $a_{P(k)} = R$, $a_{P(k+1)} = L$, the left and right coincidence limits exist and satisfy
$-2\mathrm{i}(\Psi^+ - \Psi^-) + g_0(\Psi^+ + \Psi^-) = 0$. -/
theorem nParticlePsi_contactJump {N : ℕ} (m₀ κ g₀ : ℝ) (β : Fin N → ℝ)
    (A : Equiv.Perm (Fin N) → (Fin N → ℝ) → ℂ) (P : Equiv.Perm (Fin N)) (x : Fin N → ℝ)
    (t : ℝ) (a : Fin N → SpinorComp) (k : Fin (N - 1))
    (hx_lt : ∀ m : Fin (N - 1), m ≠ k →
      x (P ⟨m.1, by omega⟩) < x (P ⟨m.1 + 1, by omega⟩))
    (hx_eq : x (P ⟨k.1, by omega⟩) = x (P ⟨k.1 + 1, by omega⟩))
    (haR : a (P ⟨k.1, by omega⟩) = .R)
    (haL : a (P ⟨k.1 + 1, by omega⟩) = .L)
    (hexch : ∀ Q : Equiv.Perm (Fin N),
      A (Q * Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) β =
        scalarSMatrix (muOfG0 g₀)
          ((β (Q ⟨k.1, by omega⟩) - β (Q ⟨k.1 + 1, by omega⟩) : ℝ) : ℂ) * A Q β) :
    let k₁ : Fin N := ⟨k.1, by omega⟩
    let k₂ : Fin N := ⟨k.1 + 1, by omega⟩
    let ψMinus := nParticleSectorTrace m₀ κ β A P x t a
    let ψPlus := nParticleSectorTrace m₀ κ β A (P * Equiv.swap k₁ k₂) x t a
    Filter.Tendsto
        (fun r ↦ nParticlePsi m₀ κ β A (Function.update x (P k₁) (x (P k₁) + r)) t a)
        (nhdsWithin 0 (Set.Iio 0)) (nhds ψMinus) ∧
      Filter.Tendsto
        (fun r ↦ nParticlePsi m₀ κ β A (Function.update x (P k₁) (x (P k₁) + r)) t a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ψPlus) ∧
      -2 * Complex.I * (ψPlus - ψMinus) + (g₀ : ℂ) * (ψPlus + ψMinus) = 0 := by
  let k₁ : Fin N := ⟨k.1, by omega⟩; let k₂ : Fin N := ⟨k.1 + 1, by omega⟩
  let i : Fin N := P k₁; let j : Fin N := P k₂
  have hk12 : k₁ ≠ k₂ := Fin.ext_iff.not.mpr (by simp [k₁, k₂])
  have hij : i ≠ j := P.injective.ne hk12
  refine ⟨tendsto_nParticlePsi_nhdsWithin_Iio m₀ κ β A P x t a k hx_lt hx_eq,
    tendsto_nParticlePsi_nhdsWithin_Ioi m₀ κ β A P x t a k hx_lt hx_eq, ?_⟩
  let ψMinus := nParticleSectorTrace m₀ κ β A P x t a
  let ψPlus := nParticleSectorTrace m₀ κ β A (P * Equiv.swap k₁ k₂) x t a
  have hconj : Equiv.swap i j * P = P * Equiv.swap k₁ k₂ := by
    ext m; dsimp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : m = k₁
    · subst h1; simp [i, j]
    · by_cases h2 : m = k₂
      · subst h2; simp [i, j]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne (P.injective.ne h1) (P.injective.ne h2)]
  let F : Equiv.Perm (Fin N) → Equiv.Perm (Fin N) → ℂ := fun Q₀ σ ↦
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * A (σ⁻¹ * Q₀) β *
      ∏ m : Fin N, hatSpinor m₀ κ (β m) (x (σ m)) t (a (σ m))
  let rest : Equiv.Perm (Fin N) → ℂ := fun σ ↦
    ∏ m ∈ (Finset.univ.erase ((σ⁻¹ * P) k₂)).erase ((σ⁻¹ * P) k₁),
      hatSpinor m₀ κ (β m) (x (σ m)) t (a (σ m))
  let X : Equiv.Perm (Fin N) → ℂ := fun σ ↦
    hatSpinor m₀ κ (β ((σ⁻¹ * P) k₁)) (x i) t .R * hatSpinor m₀ κ (β ((σ⁻¹ * P) k₂)) (x i) t .L
  let Y : Equiv.Perm (Fin N) → ℂ := fun σ ↦
    hatSpinor m₀ κ (β ((σ⁻¹ * P) k₂)) (x i) t .R * hatSpinor m₀ κ (β ((σ⁻¹ * P) k₁)) (x i) t .L
  have hpair : ∀ σ : Equiv.Perm (Fin N),
      F P σ + F P (Equiv.swap i j * σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * rest σ *
        (A (σ⁻¹ * P) β * X σ - A ((σ⁻¹ * P) * Equiv.swap k₁ k₂) β * Y σ) ∧
      F (P * Equiv.swap k₁ k₂) σ + F (P * Equiv.swap k₁ k₂) (Equiv.swap i j * σ) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * rest σ *
          (A ((σ⁻¹ * P) * Equiv.swap k₁ k₂) β * X σ - A (σ⁻¹ * P) β * Y σ) := by
    intro σ
    let Q := σ⁻¹ * P; let m₁ := Q k₁; let m₂ := Q k₂
    have hm12 : m₁ ≠ m₂ := Q.injective.ne hk12
    have hsm1 : σ m₁ = i := by simp [m₁, Q, i]
    have hsm2 : σ m₂ = j := by simp [m₂, Q, j]
    have hsign_sw : ((Equiv.Perm.sign (Equiv.swap i j * σ) : ℤ) : ℂ) =
        -((Equiv.Perm.sign σ : ℤ) : ℂ) := by
      rw [map_mul, Equiv.Perm.sign_swap hij, Units.val_mul]; simp
    have hperm1 : (Equiv.swap i j * σ)⁻¹ * P = Q * Equiv.swap k₁ k₂ := by
      rw [mul_inv_rev, Equiv.swap_inv, mul_assoc, hconj, ← mul_assoc]
    have hperm2 : (Equiv.swap i j * σ)⁻¹ * (P * Equiv.swap k₁ k₂) = Q := by
      rw [← mul_assoc, hperm1, mul_assoc, Equiv.swap_mul_self, mul_one]
    have hmem1 : m₁ ∈ Finset.univ.erase m₂ := Finset.mem_erase.mpr ⟨hm12, Finset.mem_univ _⟩
    have hprod_id : ∏ m : Fin N, hatSpinor m₀ κ (β m) (x (σ m)) t (a (σ m)) = X σ * rest σ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₂),
        ← Finset.mul_prod_erase (Finset.univ.erase m₂) _ hmem1, hsm1, hsm2, haR, haL,
        show x j = x i from hx_eq.symm]
      dsimp only [X, rest, Q, m₁, m₂]; ring
    have hprod_sw : ∏ m : Fin N, hatSpinor m₀ κ (β m) (x ((Equiv.swap i j * σ) m)) t
          (a ((Equiv.swap i j * σ) m)) = Y σ * rest σ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₂),
        ← Finset.mul_prod_erase (Finset.univ.erase m₂) _ hmem1]
      have hrest : ∏ m ∈ (Finset.univ.erase m₂).erase m₁, hatSpinor m₀ κ (β m)
            (x ((Equiv.swap i j * σ) m)) t (a ((Equiv.swap i j * σ) m)) = rest σ := by
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        have hmi : σ m ≠ i := fun h ↦
          (Finset.mem_erase.mp hm).1 (σ.injective (h.trans hsm1.symm))
        have hmj : σ m ≠ j := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (σ.injective (h.trans hsm2.symm))
        simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
      rw [show (Equiv.swap i j * σ) m₁ = j by simp [hsm1],
        show (Equiv.swap i j * σ) m₂ = i by simp [hsm2], hrest, haL, haR,
        show x j = x i from hx_eq.symm]
      dsimp only [Y]; ring
    dsimp only [F]
    rw [hsign_sw, hperm1, hperm2, show σ⁻¹ * (P * Equiv.swap k₁ k₂) = Q * Equiv.swap k₁ k₂ by
      simp [Q, mul_assoc], hprod_id, hprod_sw]
    constructor <;> ring
  have h2tr : ∀ Q₀, 2 * nParticleSectorTrace m₀ κ β A Q₀ x t a =
      ∑ σ : Equiv.Perm (Fin N), (F Q₀ σ + F Q₀ (Equiv.swap i j * σ)) := fun Q₀ ↦ by
    rw [Finset.sum_add_distrib, two_mul, nParticleSectorTrace_def]; congr 1
    exact (Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun _ ↦ rfl).symm
  have h2jump : 2 * (-2 * Complex.I * (ψPlus - ψMinus) + (g₀ : ℂ) * (ψPlus + ψMinus)) = 0 := by
    calc 2 * (-2 * Complex.I * (ψPlus - ψMinus) + (g₀ : ℂ) * (ψPlus + ψMinus))
        = -2 * Complex.I * (2 * ψPlus - 2 * ψMinus) + (g₀ : ℂ) * (2 * ψPlus + 2 * ψMinus) := by
          ring
      _ = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * rest σ *
            (-2 * Complex.I *
                ((A ((σ⁻¹ * P) * Equiv.swap k₁ k₂) β * X σ - A (σ⁻¹ * P) β * Y σ) -
                 (A (σ⁻¹ * P) β * X σ - A ((σ⁻¹ * P) * Equiv.swap k₁ k₂) β * Y σ)) +
              (g₀ : ℂ) *
                ((A ((σ⁻¹ * P) * Equiv.swap k₁ k₂) β * X σ - A (σ⁻¹ * P) β * Y σ) +
                 (A (σ⁻¹ * P) β * X σ - A ((σ⁻¹ * P) * Equiv.swap k₁ k₂) β * Y σ))) := by
          rw [h2tr P, h2tr (P * Equiv.swap k₁ k₂), ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          obtain ⟨h1, h2⟩ := hpair σ; rw [h1, h2]; ring
      _ = 0 := Finset.sum_eq_zero fun σ _ ↦ by
          dsimp only [X, Y]; rw [hexch (σ⁻¹ * P), pair_contactJump, mul_zero]
  exact (mul_eq_zero.mp h2jump).resolve_left (by norm_num)

end Papers.arxiv_2610_29998
