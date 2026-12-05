module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankur Singha, Jacob Finkenrath, Karl
   Jansen, Vipul Arora, Shinichi Nakajima, "Multilevel Plaquette-Space Sampling for Lattice
   Gauge Theories with Local Constraint Solves", arXiv:2609.35722 (v1),
   https://arxiv.org/abs/2609.35722v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2609_35722.DegreesOfFreedom
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Gauge-Independent Periodic Cochain Complex and Exact Dimension Counts

This module formalizes the periodic hypercubic cochain complex $C^0 \xrightarrow{\mathrm{d}_0}
C^1 \xrightarrow{\mathrm{d}_1} C^2 \xrightarrow{\mathrm{d}_2} C^3$, its fundamental-cycle holonomy
and two-torus flux period maps, exactness of closed cochains with vanishing periods, and the exact
dimensions $\dim B^1 = V - 1$, $\dim Z^1 = (V - 1) + d$, $\dim B^2 = (d - 1)(V - 1)$,
$\dim Z^2 = (d - 1)(V - 1) + \binom{d}{2}$, and $M - \dim Z^2 = (\binom{d}{2} - (d - 1))(V - 1)$
from `arXiv:2609.35722v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35722.Cochain0`, `Papers.arxiv_2609_35722.Cochain1`,
  `Papers.arxiv_2609_35722.Cochain2`, `Papers.arxiv_2609_35722.Cochain3`: periodic real
  $k$-cochain spaces ($k = 0, 1, 2, 3$).
- `Papers.arxiv_2609_35722.coboundary0`, `Papers.arxiv_2609_35722.coboundary1`,
  `Papers.arxiv_2609_35722.coboundary2`, `Papers.arxiv_2609_35722.holonomy1`,
  `Papers.arxiv_2609_35722.planeFlux`: linear coboundary and period functionals.
- `Papers.arxiv_2609_35722.range_coboundary0_eq_ker_coboundary1_inf_ker_holonomy1`,
  `Papers.arxiv_2609_35722.range_coboundary1_eq_ker_coboundary2_inf_ker_planeFlux`,
  `Papers.arxiv_2609_35722.surjective_planeFlux_domRestrict_ker_coboundary2`: exactness of $B^1$
  and $B^2$ and surjectivity of two-torus fluxes on locally Bianchi-closed 2-cochains.
- `Papers.arxiv_2609_35722.finrank_ker_coboundary0`,
  `Papers.arxiv_2609_35722.finrank_range_coboundary0`,
  `Papers.arxiv_2609_35722.finrank_ker_coboundary1`,
  `Papers.arxiv_2609_35722.finrank_range_coboundary1`,
  `Papers.arxiv_2609_35722.finrank_ker_coboundary2`,
  `Papers.arxiv_2609_35722.codim_ker_coboundary2`: exact cochain subspace dimensions.

## Source correspondence

- `appendix/01_degrees_of_freedom.tex` (`app:dof.cochain`, `eq:dimB2`, `eq:nlocal`, `eq:frac_app`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35722

open BigOperators

private lemma zmod_val_add_one_of_lt {n : ℕ} [NeZero n] {t : ZMod n} (h : ZMod.val t + 1 < n) :
    ZMod.val (t + 1) = ZMod.val t + 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add]
  exact ZMod.val_natCast_of_lt h

private lemma zmod_add_one_eq_zero_of_val_succ_eq {n : ℕ} [NeZero n] {t : ZMod n}
    (h : ZMod.val t + 1 = n) : t + 1 = 0 := by
  rw [← ZMod.natCast_zmod_val t, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]

/-! ### Gauge-Independent Periodic Cochain Complex -/

/-- Real 0-cochains (scalar site fields) on `TorusSite d L`. -/
abbrev Cochain0 (d : ℕ) (L : Fin d → ℕ) : Type := TorusSite d L → ℝ

/-- Real 1-cochains (link fields) on `TorusSite d L`. -/
abbrev Cochain1 (d : ℕ) (L : Fin d → ℕ) : Type := TorusSite d L → Fin d → ℝ

/-- Real 2-cochains (oriented plaquette fields) on `TorusSite d L`. -/
abbrev Cochain2 (d : ℕ) (L : Fin d → ℕ) : Type := TorusSite d L → FaceIdx d → ℝ

/-- Real 3-cochains (oriented elementary 3-cube fields) on `TorusSite d L`. -/
abbrev Cochain3 (d : ℕ) (L : Fin d → ℕ) : Type := TorusSite d L → CubeIdx d → ℝ

/-- The 0-coboundary operator $\mathrm{d}_0 : C^0 \to C^1$, $(\mathrm{d}_0 f)_\mu(x) =
f(x + \hat\mu) - f(x)$. -/
def coboundary0 {d : ℕ} {L : Fin d → ℕ} : Cochain0 d L →ₗ[ℝ] Cochain1 d L where
  toFun f x μ := f (shift x μ) - f x
  map_add' f g := by ext x μ; simp; ring
  map_smul' c f := by ext x μ; simp; ring

@[simp, grind =]
theorem coboundary0_apply {d : ℕ} {L : Fin d → ℕ} (f : Cochain0 d L) (x : TorusSite d L)
    (μ : Fin d) : coboundary0 f x μ = f (shift x μ) - f x := by rfl

/-- The 1-coboundary operator $\mathrm{d}_1 : C^1 \to C^2$ mapping link angles to unwrapped
plaquette angles `plaquetteAngle`. -/
def coboundary1 {d : ℕ} {L : Fin d → ℕ} : Cochain1 d L →ₗ[ℝ] Cochain2 d L where
  toFun θ x f := plaquetteAngle θ x f.1.1 f.1.2
  map_add' θ₁ θ₂ := by ext x f; simp [plaquetteAngle_def]; ring
  map_smul' c θ := by ext x f; simp [plaquetteAngle_def]; ring

@[simp, grind =]
theorem coboundary1_apply {d : ℕ} {L : Fin d → ℕ} (θ : Cochain1 d L) (x : TorusSite d L)
    (f : FaceIdx d) : coboundary1 θ x f = plaquetteAngle θ x f.1.1 f.1.2 := by rfl

/-- The 2-coboundary operator $\mathrm{d}_2 : C^2 \to C^3$ given by `cubeCoboundary`. -/
def coboundary2 {d : ℕ} {L : Fin d → ℕ} : Cochain2 d L →ₗ[ℝ] Cochain3 d L where
  toFun φ x c := cubeCoboundary φ x c
  map_add' φ₁ φ₂ := by ext x c; simp [cubeCoboundary_def]; ring
  map_smul' r φ := by ext x c; simp [cubeCoboundary_def]; ring

@[simp, grind =]
theorem coboundary2_apply {d : ℕ} {L : Fin d → ℕ} (φ : Cochain2 d L) (x : TorusSite d L)
    (c : CubeIdx d) : coboundary2 φ x c = cubeCoboundary φ x c := by rfl

/-- Linear two-torus flux functional integrating a 2-cochain over plane `f` via `planeFluxSum`. -/
def planeFlux {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] :
    Cochain2 d L →ₗ[ℝ] (FaceIdx d → ℝ) where
  toFun φ f := planeFluxSum φ 0 f
  map_add' φ₁ φ₂ := by ext f; simp [planeFluxSum_def, Finset.sum_add_distrib]
  map_smul' r φ := by ext f; simp [planeFluxSum_def, Finset.mul_sum]

@[simp, grind =]
theorem planeFlux_apply {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (φ : Cochain2 d L)
    (f : FaceIdx d) :
    planeFlux φ f =
      ∑ a : ZMod (L f.1.1), ∑ b : ZMod (L f.1.2),
        φ (Function.update (Function.update 0 f.1.1 a) f.1.2 b) f :=
  planeFluxSum_def φ 0 f

/-- Linear 1-cochain holonomy functional summing $\theta_\mu$ along the $\mu$-axis cycle through
the origin. -/
def holonomy1 {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] :
    Cochain1 d L →ₗ[ℝ] (Fin d → ℝ) where
  toFun θ μ := ∑ t : ZMod (L μ), θ (Function.update 0 μ t) μ
  map_add' θ₁ θ₂ := by ext μ; simp [Finset.sum_add_distrib]
  map_smul' r θ := by ext μ; simp [Finset.mul_sum]

@[simp, grind =]
theorem holonomy1_apply {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)] (θ : Cochain1 d L)
    (μ : Fin d) :
    holonomy1 θ μ = ∑ t : ZMod (L μ), θ (Function.update 0 μ t) μ := by rfl

/-- Cochain complex property $\mathrm{d}_1 \circ \mathrm{d}_0 = 0$. -/
@[simp, grind =]
theorem coboundary1_comp_coboundary0 (d : ℕ) (L : Fin d → ℕ) :
    (coboundary1 (d := d) (L := L)).comp coboundary0 = 0 := by
  ext f x ⟨⟨μ, ν⟩, _⟩
  simp only [LinearMap.comp_apply, coboundary1_apply, plaquetteAngle_def, coboundary0_apply,
    shift_comm x μ ν, LinearMap.zero_apply, Pi.zero_apply]; ring

/-- Cochain complex property $\mathrm{d}_2 \circ \mathrm{d}_1 = 0$ (unwrapped Bianchi identity). -/
@[simp, grind =]
theorem coboundary2_comp_coboundary1 (d : ℕ) (L : Fin d → ℕ) :
    (coboundary2 (d := d) (L := L)).comp coboundary1 = 0 := by
  ext θ x ⟨⟨μ, ν, ρ⟩, _⟩
  simp only [LinearMap.comp_apply, coboundary2_apply, cubeCoboundary_def, coboundary1_apply,
    plaquetteAngle_def, shift_comm x μ ν, shift_comm x μ ρ, shift_comm x ν ρ,
    LinearMap.zero_apply, Pi.zero_apply]; ring

/-- Dimension $\dim C^0 = V$ of scalar 0-cochains. -/
theorem finrank_cochain0 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (Cochain0 d L) = latticeVolume d L := by
  rw [Module.finrank_pi, card_torusSite]

/-- Dimension $\dim C^1 = d V$ of link 1-cochains. -/
theorem finrank_cochain1 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (Cochain1 d L) = d * latticeVolume d L := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    card_torusSite, smul_eq_mul, mul_comm]

/-- Dimension $\dim C^2 = \binom{d}{2} V$ of plaquette 2-cochains. -/
theorem finrank_cochain2 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (Cochain2 d L) = Nat.choose d 2 * latticeVolume d L := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, card_faceIdx, Finset.sum_const, Finset.card_univ,
    card_torusSite, smul_eq_mul, mul_comm]

private lemma eq_at_zero_of_shift_invariant {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {α : Type*} {F : TorusSite d L → α} (h : ∀ z μ, F (shift z μ) = F z) (x : TorusSite d L) :
    F x = F 0 := by
  have hnat : ∀ z μ s, F (shiftNat z μ s) = F z := fun z μ s ↦ by
    induction s with
    | zero => simp
    | succ s ih => rw [shiftNat_succ, h, ih]
  suffices hk : ∀ k ≤ d, F (combPrefix x k) = F 0 by simpa using hk d le_rfl
  intro k hk; induction k with
  | zero => simp
  | succ k ih => rw [← shiftNat_combPrefix_val x hk, hnat, ih (Nat.le_of_succ_le hk)]

/-- Because the periodic torus is connected, $\ker \mathrm{d}_0$ consists of constant 0-cochains
and has dimension $1$. -/
theorem finrank_ker_coboundary0 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (LinearMap.ker (coboundary0 (d := d) (L := L))) = 1 := by
  let e : LinearMap.ker (coboundary0 (d := d) (L := L)) ≃ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ f.1 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨fun _ ↦ c, by ext x μ; simp⟩
      left_inv := fun f ↦ by
        ext x; refine (eq_at_zero_of_shift_invariant (fun z μ ↦ sub_eq_zero.mp ?_) x).symm
        simpa using congrFun (congrFun (LinearMap.mem_ker.mp f.2) z) μ
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- The image $B^1 = \mathrm{im}\,\mathrm{d}_0$ has dimension $V - 1$. -/
theorem finrank_range_coboundary0 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (LinearMap.range (coboundary0 (d := d) (L := L))) =
      latticeVolume d L - 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (coboundary0 (d := d) (L := L))
  rw [finrank_ker_coboundary0, finrank_cochain0] at hrn; omega

private def finEquivZMod (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun k := (k.val : ZMod n)
  invFun t := ⟨ZMod.val t, ZMod.val_lt t⟩
  left_inv k := by ext; exact ZMod.val_natCast_of_lt k.isLt
  right_inv t := ZMod.natCast_zmod_val t

private lemma sum_zmod_eq_sum_range {n : ℕ} [NeZero n] (g : ZMod n → ℝ) :
    (∑ t : ZMod n, g t) = ∑ s ∈ Finset.range n, g (s : ZMod n) := by
  rw [← Equiv.sum_comp (finEquivZMod n) g, ← Fin.sum_univ_eq_sum_range]; rfl

private def lineSum {d : ℕ} {L : Fin d → ℕ} (θ : Cochain1 d L) (x : TorusSite d L) (μ : Fin d) :
    ℕ → ℝ
  | 0 => 0
  | s + 1 => lineSum θ x μ s + θ (shiftNat x μ s) μ

private lemma plaquetteAngle_eq_zero_all {d : ℕ} {L : Fin d → ℕ} {θ : Cochain1 d L}
    (hθ : θ ∈ LinearMap.ker (coboundary1 (d := d) (L := L))) (x : TorusSite d L) (μ ν : Fin d) :
    plaquetteAngle θ x μ ν = 0 := by
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · exact congrFun (congrFun (LinearMap.mem_ker.mp hθ) x) ⟨(μ, ν), hlt⟩
  · simp [plaquetteAngle_def]
  · have h := congrFun (congrFun (LinearMap.mem_ker.mp hθ) x) ⟨(ν, μ), hgt⟩
    simp only [coboundary1_apply, plaquetteAngle_def, Pi.zero_apply] at h ⊢; linarith

private lemma lineSum_shift_sub {d : ℕ} {L : Fin d → ℕ} {θ : Cochain1 d L}
    (hθ : θ ∈ LinearMap.ker (coboundary1 (d := d) (L := L)))
    (z : TorusSite d L) (μ ν : Fin d) (s : ℕ) :
    lineSum θ (shift z μ) ν s - lineSum θ z ν s = θ (shiftNat z ν s) μ - θ z μ := by
  induction s with
  | zero => simp [lineSum]
  | succ s ih =>
    have hcomm : shiftNat (shift z μ) ν s = shift (shiftNat z ν s) μ := by
      ext α; by_cases hαμ : α = μ <;> by_cases hαν : α = ν
      · subst hαμ; subst hαν; simp [shiftNat_def, shift_def]; ring
      · subst hαμ; simp [shiftNat_def, shift_def, hαν, Ne.symm hαν]
      · subst hαν; simp [shiftNat_def, shift_def, hαμ]
      · simp [shiftNat_def, shift_def, hαμ, hαν]
    have hplaq := plaquetteAngle_eq_zero_all hθ (shiftNat z ν s) μ ν
    simp only [plaquetteAngle_def] at hplaq
    simp only [lineSum, shiftNat_succ, hcomm]; linarith

private lemma lineSum_period_eq_holonomy1 {d : ℕ} {L : Fin d → ℕ} [∀ μ, NeZero (L μ)]
    {θ : Cochain1 d L} (hθ : θ ∈ LinearMap.ker (coboundary1 (d := d) (L := L)))
    (z : TorusSite d L) (μ : Fin d) :
    lineSum θ z μ (L μ) = holonomy1 θ μ := by
  rw [eq_at_zero_of_shift_invariant (F := fun w ↦ lineSum θ w μ (L μ)) (fun w α ↦ by
    have h := lineSum_shift_sub hθ w α μ (L μ)
    rw [shiftNat_period, sub_self] at h; exact sub_eq_zero.mp h) z]
  have hsum_range : ∀ s, lineSum θ 0 μ s =
      ∑ r ∈ Finset.range s, θ (Function.update 0 μ (r : ZMod (L μ))) μ := fun s ↦ by
    induction s with
    | zero => simp [lineSum]
    | succ s ih => rw [lineSum, Finset.sum_range_succ, ih]; simp [shiftNat_def]
  rw [hsum_range (L μ), holonomy1_apply, sum_zmod_eq_sum_range]

private def combSumAux {d : ℕ} {L : Fin d → ℕ} (θ : Cochain1 d L) (x : TorusSite d L) :
    ∀ k : ℕ, k ≤ d → ℝ
  | 0, _ => 0
  | k + 1, hk =>
    combSumAux θ x k (Nat.le_of_succ_le hk) +
      lineSum θ (combPrefix x k) ⟨k, hk⟩ (ZMod.val (x ⟨k, hk⟩))

/-- A 1-cochain is a coboundary $\theta = \mathrm{d}_0 f$ if and only if it is closed
($\mathrm{d}_1 \theta = 0$) and has vanishing periods around all $d$ fundamental cycles. -/
theorem range_coboundary0_eq_ker_coboundary1_inf_ker_holonomy1 (d : ℕ) (L : Fin d → ℕ)
    [∀ μ, NeZero (L μ)] :
    LinearMap.range (coboundary0 (d := d) (L := L)) =
      LinearMap.ker coboundary1 ⊓ LinearMap.ker holonomy1 := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr (LinearMap.congr_fun (coboundary1_comp_coboundary0 d L) f),
      LinearMap.mem_ker.mpr ?_⟩
    ext μ; simp only [holonomy1_apply, coboundary0_apply, Pi.zero_apply, Finset.sum_sub_distrib]
    have hsh : ∀ t : ZMod (L μ),
        shift (Function.update (0 : TorusSite d L) μ t) μ =
          Function.update (0 : TorusSite d L) μ (t + 1) := by
      intro t; ext ν; by_cases hν : ν = μ
      · subst hν; simp
      · simp [hν]
    simp_rw [hsh]
    have hsum := Equiv.sum_comp (Equiv.addRight (1 : ZMod (L μ)))
      (fun t ↦ f (Function.update (0 : TorusSite d L) μ t))
    change (∑ t, f (Function.update 0 μ (t + 1))) = ∑ t, f (Function.update 0 μ t) at hsum
    rw [hsum, sub_self]
  · rintro θ ⟨hθ1, hθh⟩
    refine ⟨fun x ↦ combSumAux θ x d le_rfl, ?_⟩
    ext x μ
    suffices hstep : ∀ k (hk : k ≤ d),
        combSumAux θ (shift x μ) k hk - combSumAux θ x k hk =
          if μ.val < k then θ (combPrefix x k) μ else 0 by
      simpa [μ.isLt, combPrefix_all, coboundary0_apply] using hstep d le_rfl
    intro k hk; induction k with
    | zero => simp [combSumAux]
    | succ k ih =>
      simp only [combSumAux]
      rw [show (combSumAux θ (shift x μ) k (Nat.le_of_succ_le hk) +
            lineSum θ (combPrefix (shift x μ) k) ⟨k, hk⟩ (ZMod.val (shift x μ ⟨k, hk⟩))) -
          (combSumAux θ x k (Nat.le_of_succ_le hk) +
            lineSum θ (combPrefix x k) ⟨k, hk⟩ (ZMod.val (x ⟨k, hk⟩))) =
          (combSumAux θ (shift x μ) k (Nat.le_of_succ_le hk) -
            combSumAux θ x k (Nat.le_of_succ_le hk)) +
          (lineSum θ (combPrefix (shift x μ) k) ⟨k, hk⟩ (ZMod.val (shift x μ ⟨k, hk⟩)) -
            lineSum θ (combPrefix x k) ⟨k, hk⟩ (ZMod.val (x ⟨k, hk⟩))) by ring,
        ih (Nat.le_of_succ_le hk)]
      rcases lt_trichotomy μ.val k with hlt | heq | hgt
      · have hne : (⟨k, hk⟩ : Fin d) ≠ μ := fun h ↦ by rw [← h] at hlt; exact lt_irrefl _ hlt
        have hpre_sh : combPrefix (shift x μ) k = shift (combPrefix x k) μ := by
          ext α; by_cases hαμ : α = μ
          · subst hαμ; simp [combPrefix_apply, hlt]
          · simp [combPrefix_apply, shift_apply_of_ne _ hαμ]
        have hlt' : μ.val < k + 1 := Nat.lt_succ_of_lt hlt
        simp only [hlt, hlt', ↓reduceIte, hpre_sh, shift_apply_of_ne x hne,
          lineSum_shift_sub hθ1, shiftNat_combPrefix_val x hk]; ring
      · have hμ : (⟨k, hk⟩ : Fin d) = μ := Fin.ext heq.symm
        have hnlt : ¬ μ.val < k := by omega
        have hlt' : μ.val < k + 1 := by omega
        have hpre_eq : combPrefix (shift x μ) k = combPrefix x k := by
          ext α; simp only [combPrefix_apply]; split_ifs with hα
          · exact shift_apply_of_ne x (fun h ↦ by subst h; omega)
          · rfl
        have hsh := shiftNat_combPrefix_val x hk
        rw [hμ] at hsh ⊢
        simp only [hnlt, hlt', ↓reduceIte, zero_add, hpre_eq]
        by_cases hwrap : ZMod.val (x μ) + 1 < L μ
        · have hv : ZMod.val (shift x μ μ) = ZMod.val (x μ) + 1 := by
            rw [shift_apply_self]; exact zmod_val_add_one_of_lt hwrap
          rw [hv, lineSum, add_sub_cancel_left, hsh]
        · have hv_eq : ZMod.val (x μ) + 1 = L μ := by have := ZMod.val_lt (x μ); omega
          have hsh0 : shift x μ μ = 0 := by
            rw [shift_apply_self]; exact zmod_add_one_eq_zero_of_val_succ_eq hv_eq
          have hper : lineSum θ (combPrefix x k) μ (L μ) = 0 := by
            rw [lineSum_period_eq_holonomy1 hθ1]
            exact congrFun (LinearMap.mem_ker.mp hθh) μ
          rw [← hv_eq, lineSum, hsh] at hper
          rw [hsh0, ZMod.val_zero, lineSum]; linarith
      · have hne : (⟨k, hk⟩ : Fin d) ≠ μ := fun h ↦ by rw [← h] at hgt; exact lt_irrefl _ hgt
        have hpre_eq : combPrefix (shift x μ) k = combPrefix x k := by
          ext α; simp only [combPrefix_apply]; split_ifs with hα
          · exact shift_apply_of_ne x (fun h ↦ by subst h; omega)
          · rfl
        have hnlt : ¬ μ.val < k := by omega
        have hnlt' : ¬ μ.val < k + 1 := by omega
        simp [hnlt, hnlt', hpre_eq, shift_apply_of_ne x hne]

private def harmonic1 {d : ℕ} {L : Fin d → ℕ} (μ : Fin d) : Cochain1 d L :=
  fun x α ↦ if α = μ ∧ x μ = 0 then 1 else 0

private lemma harmonic1_mem_ker_coboundary1 {d : ℕ} {L : Fin d → ℕ} (μ : Fin d) :
    harmonic1 μ ∈ LinearMap.ker (coboundary1 (d := d) (L := L)) := by
  rw [LinearMap.mem_ker]; ext x ⟨⟨α, β⟩, hαβ⟩
  simp only [coboundary1_apply, plaquetteAngle_def, harmonic1, Pi.zero_apply]
  by_cases hα : α = μ <;> by_cases hβ : β = μ
  · subst hα; subst hβ; exact absurd hαβ (lt_irrefl _)
  · subst hα; simp [hαβ.ne, hαβ.ne']
  · subst hβ; simp [hαβ.ne, hαβ.ne']
  · simp [hα, hβ]

/-- Exact dimension $\dim Z^1 = (V - 1) + d$ of closed 1-cochains $\ker \mathrm{d}_1$. -/
theorem finrank_ker_coboundary1 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (LinearMap.ker (coboundary1 (d := d) (L := L))) =
      (latticeVolume d L - 1) + d := by
  let hMap := (holonomy1 (d := d) (L := L)).domRestrict (LinearMap.ker coboundary1)
  have hsurj : Function.Surjective hMap := fun w ↦ by
    refine ⟨∑ μ : Fin d, w μ • ⟨harmonic1 μ, harmonic1_mem_ker_coboundary1 μ⟩, ?_⟩
    ext ν; simp only [hMap, LinearMap.domRestrict_apply, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, holonomy1_apply, harmonic1]
    have hval : ∀ μ : Fin d,
        (∑ t : ZMod (L ν), if ν = μ ∧ Function.update (0 : TorusSite d L) ν t μ = 0
          then (1 : ℝ) else 0) = if μ = ν then 1 else 0 := fun μ ↦ by
      by_cases hμ : μ = ν
      · subst hμ; simp
      · simp [Ne.symm hμ, hμ]
    simp_rw [hval]; simp
  have hrng : Module.finrank ℝ (LinearMap.range hMap) = d := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hker_eq : Submodule.map (LinearMap.ker coboundary1).subtype (LinearMap.ker hMap) =
      LinearMap.ker (coboundary1 (d := d) (L := L)) ⊓ LinearMap.ker holonomy1 := by
    ext θ; simp [hMap, and_comm]
  have hker_finrank : Module.finrank ℝ (LinearMap.ker hMap) = latticeVolume d L - 1 := by
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker coboundary1) (LinearMap.ker hMap),
      hker_eq, ← range_coboundary0_eq_ker_coboundary1_inf_ker_holonomy1, finrank_range_coboundary0]
  have hrn := LinearMap.finrank_range_add_finrank_ker hMap
  rw [hrng, hker_finrank] at hrn; omega

/-- Exact dimension $\dim B^2 = (d - 1)(V - 1)$ of link-generated plaquette 2-cochains
$\mathrm{im}\,\mathrm{d}_1$. -/
theorem finrank_range_coboundary1 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (LinearMap.range (coboundary1 (d := d) (L := L))) =
      (d - 1) * (latticeVolume d L - 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (coboundary1 (d := d) (L := L))
  rw [finrank_ker_coboundary1, finrank_cochain1] at hrn
  cases d with
  | zero =>
    simp only [latticeVolume_def, Finset.univ_eq_empty, Finset.prod_empty, tsub_self,
      mul_zero, zero_mul, add_zero] at hrn ⊢
    exact hrn
  | succ k =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (latticeVolume_pos (k + 1) L)
    change Module.finrank ℝ (LinearMap.range coboundary1) +
        ((latticeVolume (k + 1) L - 1) + (k + 1)) =
      (k + 1) * latticeVolume (k + 1) L at hrn
    change Module.finrank ℝ (LinearMap.range coboundary1) = k * (latticeVolume (k + 1) L - 1)
    rw [hm, Nat.add_sub_cancel_left] at hrn ⊢
    have hexp : (k + 1) * (1 + m) = k * m + (m + (k + 1)) := by ring
    rw [hexp] at hrn
    omega

private def joinSite {d : ℕ} {L : Fin (d + 1) → ℕ}
    (x' : TorusSite d (fun α ↦ L α.castSucc)) (t : ZMod (L (Fin.last d))) :
    TorusSite (d + 1) L := Fin.lastCases t x'

private def initSite {d : ℕ} {L : Fin (d + 1) → ℕ} (x : TorusSite (d + 1) L) :
    TorusSite d (fun α ↦ L α.castSucc) := fun α ↦ x α.castSucc

@[simp]
private lemma joinSite_last {d : ℕ} {L : Fin (d + 1) → ℕ}
    (x' : TorusSite d (fun α ↦ L α.castSucc)) (t : ZMod (L (Fin.last d))) :
    joinSite x' t (Fin.last d) = t := Fin.lastCases_last

@[simp]
private lemma joinSite_castSucc {d : ℕ} {L : Fin (d + 1) → ℕ}
    (x' : TorusSite d (fun α ↦ L α.castSucc)) (t : ZMod (L (Fin.last d))) (α : Fin d) :
    joinSite x' t α.castSucc = x' α := Fin.lastCases_castSucc α

@[simp]
private lemma joinSite_init_last {d : ℕ} {L : Fin (d + 1) → ℕ} (x : TorusSite (d + 1) L) :
    joinSite (initSite x) (x (Fin.last d)) = x := by
  ext μ; cases μ using Fin.lastCases <;> simp [initSite]

@[simp]
private lemma initSite_joinSite {d : ℕ} {L : Fin (d + 1) → ℕ}
    (x' : TorusSite d (fun α ↦ L α.castSucc)) (t : ZMod (L (Fin.last d))) :
    initSite (joinSite x' t) = x' := by ext α; simp [initSite]

private lemma shift_joinSite_castSucc {d : ℕ} {L : Fin (d + 1) → ℕ}
    (x' : TorusSite d (fun α ↦ L α.castSucc)) (t : ZMod (L (Fin.last d))) (α : Fin d) :
    shift (joinSite x' t) α.castSucc = joinSite (shift x' α) t := by
  ext μ; cases μ using Fin.lastCases with
  | last => simp [(Fin.castSucc_lt_last α).ne']
  | cast β =>
    by_cases h : β = α
    · subst h; simp
    · simp [Fin.castSucc_inj.not.mpr h, h]

private lemma shift_joinSite_last {d : ℕ} {L : Fin (d + 1) → ℕ}
    (x' : TorusSite d (fun α ↦ L α.castSucc)) (t : ZMod (L (Fin.last d))) :
    shift (joinSite x' t) (Fin.last d) = joinSite x' (t + 1) := by
  ext μ; cases μ using Fin.lastCases with
  | last => simp
  | cast β => simp [(Fin.castSucc_lt_last β).ne]

/-- Exactness of $C^1 \to C^2 \to C^3 \oplus \mathbb{R}^{\binom{d}{2}}$: a 2-cochain $\varphi$ is
generated by link angles ($\varphi \in \mathrm{im}\,\mathrm{d}_1$) if and only if it satisfies all
local 3-cube Bianchi identities ($\mathrm{d}_2 \varphi = 0$) and has zero total flux on every
coordinate two-torus. -/
theorem range_coboundary1_eq_ker_coboundary2_inf_ker_planeFlux (d : ℕ) (L : Fin d → ℕ)
    [∀ μ, NeZero (L μ)] :
    LinearMap.range (coboundary1 (d := d) (L := L)) =
      LinearMap.ker coboundary2 ⊓ LinearMap.ker planeFlux := by
  apply le_antisymm
  · rintro _ ⟨θ, rfl⟩
    refine ⟨LinearMap.mem_ker.mpr (LinearMap.congr_fun (coboundary2_comp_coboundary1 d L) θ),
      LinearMap.mem_ker.mpr ?_⟩
    ext ⟨⟨μ, ν⟩, hμν⟩
    simp only [planeFlux_apply, coboundary1_apply, plaquetteAngle_def, Pi.zero_apply]
    let pt := fun (a : ZMod (L μ)) (b : ZMod (L ν)) ↦
      Function.update (Function.update (0 : TorusSite d L) μ a) ν b
    have hshμ : ∀ a b, shift (pt a b) μ = pt (a + 1) b := fun a b ↦ by
      ext α; by_cases hαμ : α = μ
      · subst hαμ; simp [pt, hμν.ne]
      · by_cases hαν : α = ν
        · subst hαν; simp [pt, hμν.ne']
        · simp [pt, hαμ, hαν]
    have hshν : ∀ a b, shift (pt a b) ν = pt a (b + 1) := fun a b ↦ by
      ext α; by_cases hαν : α = ν
      · subst hαν; simp [pt]
      · simp [pt, hαν]
    change (∑ a, ∑ b, (θ (pt a b) μ + θ (shift (pt a b) μ) ν -
      θ (shift (pt a b) ν) μ - θ (pt a b) ν)) = 0
    simp_rw [hshμ, hshν]
    have h1 : (∑ a, ∑ b, θ (pt a (b + 1)) μ) = ∑ a, ∑ b, θ (pt a b) μ :=
      Finset.sum_congr rfl fun a _ ↦
        Equiv.sum_comp (Equiv.addRight (1 : ZMod (L ν))) (fun b ↦ θ (pt a b) μ)
    have h2 : (∑ a, ∑ b, θ (pt (a + 1) b) ν) = ∑ a, ∑ b, θ (pt a b) ν := by
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦
        Equiv.sum_comp (Equiv.addRight (1 : ZMod (L μ))) (fun a ↦ θ (pt a b) ν)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]; ring
  · induction d with
    | zero => rintro φ _; refine ⟨0, ?_⟩; ext x ⟨⟨μ, _⟩, _⟩; exact Fin.elim0 μ
    | succ d ih =>
      rintro φ ⟨hφ2, hφf⟩
      let L' : Fin d → ℕ := fun α ↦ L α.castSucc
      have : ∀ α, NeZero (L' α) := fun α ↦ inferInstanceAs (NeZero (L α.castSucc))
      let φ₀ : Cochain2 d L' := fun x' f' ↦
        φ (joinSite x' 0) ⟨(f'.1.1.castSucc, f'.1.2.castSucc), f'.2⟩
      have hφ₀_ker2 : φ₀ ∈ LinearMap.ker (coboundary2 (d := d) (L := L')) := by
        rw [LinearMap.mem_ker]; ext x' ⟨⟨α, β, γ⟩, hαβ, hβγ⟩
        simpa [coboundary2_apply, cubeCoboundary_def, φ₀, shift_joinSite_castSucc] using
          congrFun (congrFun (LinearMap.mem_ker.mp hφ2) (joinSite x' 0))
            ⟨(α.castSucc, β.castSucc, γ.castSucc), hαβ, hβγ⟩
      have hφ₀_flux : φ₀ ∈ LinearMap.ker (planeFlux (d := d) (L := L')) := by
        rw [LinearMap.mem_ker]; ext ⟨⟨α, β⟩, hαβ⟩
        have hf := congrFun (LinearMap.mem_ker.mp hφf) ⟨(α.castSucc, β.castSucc), hαβ⟩
        simp only [planeFlux_apply, Pi.zero_apply, φ₀] at hf ⊢
        have hpt : ∀ (a : ZMod (L' α)) (b : ZMod (L' β)),
            joinSite (Function.update (Function.update (0 : TorusSite d L') α a) β b) 0 =
              Function.update (Function.update (0 : TorusSite (d + 1) L) α.castSucc a)
                β.castSucc b := fun a b ↦ by
          ext μ; cases μ using Fin.lastCases with
          | last => simp [(Fin.castSucc_lt_last α).ne', (Fin.castSucc_lt_last β).ne']
          | cast ρ =>
            by_cases hρβ : ρ = β
            · subst hρβ; simp
            · by_cases hρα : ρ = α
              · subst hρα; simp [hρβ, Fin.castSucc_inj.not.mpr hρβ]
              · simp [hρα, hρβ, Fin.castSucc_inj.not.mpr hρα, Fin.castSucc_inj.not.mpr hρβ]
        simp_rw [hpt]; exact hf
      obtain ⟨θ₀, hθ₀⟩ := ih L' ⟨hφ₀_ker2, hφ₀_flux⟩
      let fLast : Fin d → FaceIdx (d + 1) :=
        fun α ↦ ⟨(α.castSucc, Fin.last d), Fin.castSucc_lt_last α⟩
      let ψ : Cochain1 d L' := fun x' α ↦
        ∑ t : ZMod (L (Fin.last d)), φ (joinSite x' t) (fLast α)
      have hψ_ker1 : ψ ∈ LinearMap.ker (coboundary1 (d := d) (L := L')) := by
        rw [LinearMap.mem_ker]; ext x' ⟨⟨α, β⟩, hαβ⟩
        simp only [coboundary1_apply, plaquetteAngle_def, ψ, Pi.zero_apply]
        let fαβ : FaceIdx (d + 1) := ⟨(α.castSucc, β.castSucc), hαβ⟩
        have hcube : ∀ t : ZMod (L (Fin.last d)),
            (φ (joinSite (shift x' α) t) (fLast β) - φ (joinSite x' t) (fLast β)) -
              (φ (joinSite (shift x' β) t) (fLast α) - φ (joinSite x' t) (fLast α)) +
              (φ (joinSite x' (t + 1)) fαβ - φ (joinSite x' t) fαβ) = 0 := fun t ↦ by
          simpa [coboundary2_apply, cubeCoboundary_def, shift_joinSite_castSucc,
            shift_joinSite_last, fLast, fαβ] using
            congrFun (congrFun (LinearMap.mem_ker.mp hφ2) (joinSite x' t))
              ⟨(α.castSucc, β.castSucc, Fin.last d), hαβ, Fin.castSucc_lt_last β⟩
        have hsum := Finset.sum_eq_zero (s := Finset.univ) fun (t : ZMod (L (Fin.last d))) _ ↦
          hcube t
        have htel : (∑ t : ZMod (L (Fin.last d)),
            (φ (joinSite x' (t + 1)) fαβ - φ (joinSite x' t) fαβ)) = 0 := by
          have heq := Equiv.sum_comp (Equiv.addRight (1 : ZMod (L (Fin.last d))))
            (fun t ↦ φ (joinSite x' t) fαβ)
          change (∑ t, φ (joinSite x' (t + 1)) fαβ) = ∑ t, φ (joinSite x' t) fαβ at heq
          rw [Finset.sum_sub_distrib, heq, sub_self]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, htel, add_zero] at hsum
        linarith
      have hψ_hol : ψ ∈ LinearMap.ker (holonomy1 (d := d) (L := L')) := by
        rw [LinearMap.mem_ker]; ext α
        have hf := congrFun (LinearMap.mem_ker.mp hφf) (fLast α)
        simp only [planeFlux_apply, Pi.zero_apply, fLast] at hf
        simp only [holonomy1_apply, ψ, Pi.zero_apply]
        have hpt : ∀ (a : ZMod (L' α)) (t : ZMod (L (Fin.last d))),
            joinSite (Function.update (0 : TorusSite d L') α a) t =
              Function.update (Function.update (0 : TorusSite (d + 1) L) α.castSucc a)
                (Fin.last d) t := fun a t ↦ by
          ext μ; cases μ using Fin.lastCases with
          | last => simp
          | cast ρ =>
            by_cases hρ : ρ = α
            · subst hρ; simp [(Fin.castSucc_lt_last ρ).ne]
            · simp [hρ, Fin.castSucc_inj.not.mpr hρ, (Fin.castSucc_lt_last ρ).ne]
        simp_rw [hpt]; exact hf
      obtain ⟨g, hg⟩ : ψ ∈ LinearMap.range (coboundary0 (d := d) (L := L')) := by
        rw [range_coboundary0_eq_ker_coboundary1_inf_ker_holonomy1]; exact ⟨hψ_ker1, hψ_hol⟩
      let θ : Cochain1 (d + 1) L := fun x μ ↦
        Fin.lastCases
          (if ZMod.val (x (Fin.last d)) + 1 = L (Fin.last d) then g (initSite x) else 0)
          (fun α ↦ θ₀ (initSite x) α -
            ∑ s ∈ Finset.range (ZMod.val (x (Fin.last d))),
              φ (joinSite (initSite x) (s : ZMod (L (Fin.last d)))) (fLast α)) μ
      refine ⟨θ, ?_⟩
      ext x ⟨⟨μ, ν⟩, hμν⟩
      rw [← joinSite_init_last x]
      set x' := initSite x; set t := x (Fin.last d)
      cases μ using Fin.lastCases <;> cases ν using Fin.lastCases
      · exact absurd hμν (lt_irrefl _)
      · rename_i β; exact absurd hμν (not_lt_of_gt (Fin.castSucc_lt_last β))
      · rename_i α
        have hf_eq : (⟨(α.castSucc, Fin.last d), hμν⟩ : FaceIdx (d + 1)) = fLast α := rfl
        rw [hf_eq, coboundary1_apply, plaquetteAngle_def, shift_joinSite_castSucc,
          shift_joinSite_last]
        simp only [θ, fLast, Fin.lastCases_castSucc, Fin.lastCases_last, initSite_joinSite,
          joinSite_last]
        by_cases ht : ZMod.val t + 1 < L (Fin.last d)
        · have hne_eq : ¬ ZMod.val t + 1 = L (Fin.last d) := by omega
          simp only [hne_eq, ↓reduceIte, zmod_val_add_one_of_lt ht, Finset.sum_range_succ,
            ZMod.natCast_zmod_val]; ring
        · have ht_eq : ZMod.val t + 1 = L (Fin.last d) := by have := ZMod.val_lt t; omega
          have ht1 : t + 1 = 0 := zmod_add_one_eq_zero_of_val_succ_eq ht_eq
          have hrange : Finset.range (L (Fin.last d)) = Finset.range (ZMod.val t + 1) :=
            congrArg Finset.range ht_eq.symm
          have hgα : g (shift x' α) - g x' =
              ∑ s ∈ Finset.range (L (Fin.last d)),
                φ (joinSite x' (s : ZMod (L (Fin.last d)))) (fLast α) := by
            have h1 := congrFun (congrFun hg x') α
            simp only [coboundary0_apply, ψ] at h1
            rw [h1, sum_zmod_eq_sum_range]
          rw [hrange, Finset.sum_range_succ, ZMod.natCast_zmod_val] at hgα
          simp only [ht_eq, ↓reduceIte, ht1, ZMod.val_zero, Finset.sum_range_zero, sub_zero]
          linarith
      · rename_i α β
        have hαβ : α < β := hμν
        rw [coboundary1_apply, plaquetteAngle_def, shift_joinSite_castSucc, shift_joinSite_castSucc]
        simp only [θ, Fin.lastCases_castSucc, initSite_joinSite, joinSite_last]
        let fαβ : FaceIdx (d + 1) := ⟨(α.castSucc, β.castSucc), hαβ⟩
        have hθ₀_eq : plaquetteAngle θ₀ x' α β = φ (joinSite x' 0) fαβ := by
          simpa [coboundary1_apply, φ₀, fαβ] using congrFun (congrFun hθ₀ x') ⟨(α, β), hαβ⟩
        have htel : ∀ k, k ≤ L (Fin.last d) →
            (∑ s ∈ Finset.range k,
              (φ (joinSite x' (s : ZMod (L (Fin.last d)))) (fLast α) +
                φ (joinSite (shift x' α) (s : ZMod (L (Fin.last d)))) (fLast β) -
                φ (joinSite (shift x' β) (s : ZMod (L (Fin.last d)))) (fLast α) -
                φ (joinSite x' (s : ZMod (L (Fin.last d)))) (fLast β))) =
              φ (joinSite x' 0) fαβ -
                φ (joinSite x' (k : ZMod (L (Fin.last d)))) fαβ := fun k hk ↦ by
          induction k with
          | zero => simp
          | succ k ihk =>
            have hc := congrFun (congrFun (LinearMap.mem_ker.mp hφ2)
              (joinSite x' (k : ZMod (L (Fin.last d)))))
              ⟨(α.castSucc, β.castSucc, Fin.last d), hαβ, Fin.castSucc_lt_last β⟩
            simp only [coboundary2_apply, cubeCoboundary_def, shift_joinSite_castSucc,
              shift_joinSite_last, Pi.zero_apply] at hc
            change _ - _ + (φ (joinSite x' ((k : ZMod _) + 1)) fαβ -
              φ (joinSite x' (k : ZMod _)) fαβ) = 0 at hc
            rw [Finset.sum_range_succ, ihk (Nat.le_of_succ_le hk), Nat.cast_succ]; linarith [hc]
        have ht_tel := htel (ZMod.val t) (le_of_lt (ZMod.val_lt t))
        rw [ZMod.natCast_zmod_val] at ht_tel
        simp only [plaquetteAngle_def] at hθ₀_eq
        have hlin : (θ₀ x' α - ∑ s ∈ Finset.range (ZMod.val t),
              φ (joinSite x' (s : ZMod (L (Fin.last d)))) (fLast α)) +
            (θ₀ (shift x' α) β - ∑ s ∈ Finset.range (ZMod.val t),
              φ (joinSite (shift x' α) (s : ZMod (L (Fin.last d)))) (fLast β)) -
            (θ₀ (shift x' β) α - ∑ s ∈ Finset.range (ZMod.val t),
              φ (joinSite (shift x' β) (s : ZMod (L (Fin.last d)))) (fLast α)) -
            (θ₀ x' β - ∑ s ∈ Finset.range (ZMod.val t),
              φ (joinSite x' (s : ZMod (L (Fin.last d)))) (fLast β)) =
            (θ₀ x' α + θ₀ (shift x' α) β - θ₀ (shift x' β) α - θ₀ x' β) -
            ∑ s ∈ Finset.range (ZMod.val t),
              (φ (joinSite x' (s : ZMod (L (Fin.last d)))) (fLast α) +
                φ (joinSite (shift x' α) (s : ZMod (L (Fin.last d)))) (fLast β) -
                φ (joinSite (shift x' β) (s : ZMod (L (Fin.last d)))) (fLast α) -
                φ (joinSite x' (s : ZMod (L (Fin.last d)))) (fLast β)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
        rw [hlin, hθ₀_eq, ht_tel]; ring

private def harmonic2 {d : ℕ} {L : Fin d → ℕ} (f : FaceIdx d) : Cochain2 d L :=
  fun x g ↦ if g = f ∧ x f.1.1 = 0 ∧ x f.1.2 = 0 then 1 else 0

private lemma harmonic2_mem_ker_coboundary2 {d : ℕ} {L : Fin d → ℕ} (f : FaceIdx d) :
    harmonic2 f ∈ LinearMap.ker (coboundary2 (d := d) (L := L)) := by
  rw [LinearMap.mem_ker]; ext x ⟨⟨μ, ν, ρ⟩, hμν, hνρ⟩
  simp only [coboundary2_apply, cubeCoboundary_def, Pi.zero_apply]
  have hdiff : ∀ (α : Fin d) (g : FaceIdx d), α ≠ g.1.1 → α ≠ g.1.2 →
      harmonic2 f (shift x α) g - harmonic2 f x g = 0 := fun α g h1 h2 ↦ by
    by_cases hgf : g = f
    · subst hgf; simp [harmonic2, h1.symm, h2.symm]
    · simp [harmonic2, hgf]
  rw [hdiff μ ⟨(ν, ρ), hνρ⟩ hμν.ne (lt_trans hμν hνρ).ne,
    hdiff ν ⟨(μ, ρ), lt_trans hμν hνρ⟩ hμν.ne' hνρ.ne,
    hdiff ρ ⟨(μ, ν), hμν⟩ (lt_trans hμν hνρ).ne' hνρ.ne']; ring

/-- Every prescribed two-torus flux vector `w : FaceIdx d → ℝ` is realized by a locally
Bianchi-closed 2-cochain (`φ ∈ ker coboundary2`). -/
theorem surjective_planeFlux_domRestrict_ker_coboundary2 (d : ℕ) (L : Fin d → ℕ)
    [∀ μ, NeZero (L μ)] :
    Function.Surjective ((planeFlux (d := d) (L := L)).domRestrict (LinearMap.ker coboundary2)) :=
  fun w ↦ by
  refine ⟨∑ f : FaceIdx d, w f • ⟨harmonic2 f, harmonic2_mem_ker_coboundary2 f⟩, ?_⟩
  ext g; simp only [LinearMap.domRestrict_apply, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, planeFlux_apply, harmonic2]
  have hval : ∀ f : FaceIdx d,
      (∑ a : ZMod (L g.1.1), ∑ b : ZMod (L g.1.2),
        if g = f ∧
          Function.update (Function.update (0 : TorusSite d L) g.1.1 a) g.1.2 b f.1.1 = 0 ∧
          Function.update (Function.update (0 : TorusSite d L) g.1.1 a) g.1.2 b f.1.2 = 0
        then (1 : ℝ) else 0) = if f = g then 1 else 0 := fun f ↦ by
    by_cases hfg : f = g
    · subst hfg
      have hup1 : ∀ a b,
          Function.update (Function.update (0 : TorusSite d L) f.1.1 a) f.1.2 b f.1.1 = a :=
        fun a b ↦ by rw [Function.update_of_ne f.2.ne, Function.update_self]
      have hup2 : ∀ a b,
          Function.update (Function.update (0 : TorusSite d L) f.1.1 a) f.1.2 b f.1.2 = b :=
        fun a b ↦ Function.update_self _ _ _
      simp_rw [hup1, hup2, true_and, ite_and]; simp
    · simp [Ne.symm hfg, hfg]
  simp_rw [hval]; simp

/-- Exact dimension $\dim Z^2 = (d - 1)(V - 1) + \binom{d}{2}$ of locally Bianchi-satisfying
plaquette 2-cochains $\ker \mathrm{d}_2$. -/
theorem finrank_ker_coboundary2 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (LinearMap.ker (coboundary2 (d := d) (L := L))) =
      (d - 1) * (latticeVolume d L - 1) + Nat.choose d 2 := by
  let fMap := (planeFlux (d := d) (L := L)).domRestrict (LinearMap.ker coboundary2)
  have hsurj : Function.Surjective fMap := surjective_planeFlux_domRestrict_ker_coboundary2 d L
  have hrng : Module.finrank ℝ (LinearMap.range fMap) = Nat.choose d 2 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, card_faceIdx]
  have hker_eq : Submodule.map (LinearMap.ker coboundary2).subtype (LinearMap.ker fMap) =
      LinearMap.ker (coboundary2 (d := d) (L := L)) ⊓ LinearMap.ker planeFlux := by
    ext φ; simp [fMap, and_comm]
  have hker_finrank : Module.finrank ℝ (LinearMap.ker fMap) =
      (d - 1) * (latticeVolume d L - 1) := by
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker coboundary2) (LinearMap.ker fMap),
      hker_eq, ← range_coboundary1_eq_ker_coboundary2_inf_ker_planeFlux, finrank_range_coboundary1]
  have hrn := LinearMap.finrank_range_add_finrank_ker fMap
  rw [hrng, hker_finrank] at hrn; omega

/-- The codimension $M - \dim Z^2$ of local Bianchi-satisfying 2-cochains inside $C^2$ equals the
independent local Bianchi relation count $(\binom{d}{2} - (d - 1))(V - 1)$. -/
theorem codim_ker_coboundary2 (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    Module.finrank ℝ (Cochain2 d L) -
      Module.finrank ℝ (LinearMap.ker (coboundary2 (d := d) (L := L))) =
      (Nat.choose d 2 - (d - 1)) * (latticeVolume d L - 1) := by
  rw [finrank_cochain2, finrank_ker_coboundary2]
  by_cases hd : 2 ≤ d
  · have hV : 1 ≤ latticeVolume d L := latticeVolume_pos d L
    have hloc := localBianchiCount_add_choose_eq_determined hd hV
    have hplq := plaquetteCount_eq_free_add_determined hd hV
    simp only [localBianchiCount_def, plaquetteCount_def, freePlaquetteCount_def,
      determinedPlaquetteCount_def] at hloc hplq
    omega
  · interval_cases d <;> simp

end Papers.arxiv_2609_35722
