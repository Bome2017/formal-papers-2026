module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34755.DGScheme

/-!
# One-Dimensional SBP Prefix-Flux, RRG Subcell Algebra, and `Y`/`J` Subcell Rewrites

This module formalizes the one-dimensional summation-by-parts (SBP) subcell telescoping operators
and the conservative (`Y`, `ρ`) and thermal-impulse (`J`) subcell rewrites of `GC-DG` in Lean
under standard Lean axioms:
* quadrature-integrated conservative flux-differencing residuals `consResidual1D`, skew-symmetric
  conservative residuals `consSkewResidual1D`, high-order prefix subcell fluxes `consPrefixFlux`,
  and the exact conservative skew and telescoping theorem `consPrefixFlux_sub_eq`;
* Rueda-Ramírez–Gassner (RRG) directed nonconservative interface quantities `rrgInterfaceG`,
  directed subcell fluctuations `rrgFluctPlus` and `rrgFluctMinus`, boundary evaluations, and the
  general 1D nonconservative telescoping identity `rrgFluctPlus_add_rrgFluctMinus_eq`;
* high-order 2D conservative prefix subcell fluxes (`consSubcellFluxYX`..`consSubcellFluxRhoY`)
  and exact telescoping rewrites (`gcdgRHS_Y_eq_subcell`, `gcdgDensitySpatialOp_eq_subcell`);
* endpoint local-times-symmetric factorization (`twoPtFluxJ`, `locOpJ`, `twoPtSymVel`,
  `twoPtFluxA`, `locOpA`, `rem_G_endpoint_subcell`) and thermal-impulse RRG subcell equivalence
  (`fluctJPlus1D`, `fluctJMinus1D`, `subcellFluctJPlusX`..`subcellFluctJMinusY`,
  `gcdgSpatialOp_J_eq_subcell`).

## Main declarations

* `Papers.arxiv_2610_34755.consResidual1D`, `Papers.arxiv_2610_34755.consSkewResidual1D`,
  `Papers.arxiv_2610_34755.consPrefixFlux`, `Papers.arxiv_2610_34755.consPrefixFlux_sub_eq`.
* `Papers.arxiv_2610_34755.rrgInterfaceG`, `Papers.arxiv_2610_34755.rrgFluctPlus`,
  `Papers.arxiv_2610_34755.rrgFluctMinus`,
  `Papers.arxiv_2610_34755.rrgFluctPlus_add_rrgFluctMinus_eq`.
* `Papers.arxiv_2610_34755.consSubcellFluxYX`..`Papers.arxiv_2610_34755.consSubcellFluxRhoY`,
  `Papers.arxiv_2610_34755.gcdgRHS_Y_eq_subcell`,
  `Papers.arxiv_2610_34755.gcdgDensitySpatialOp_eq_subcell`.
* `Papers.arxiv_2610_34755.rem_G_endpoint_subcell`,
  `Papers.arxiv_2610_34755.subcellFluctJPlusX`..`Papers.arxiv_2610_34755.subcellFluctJMinusY`,
  `Papers.arxiv_2610_34755.gcdgSpatialOp_J_eq_subcell`.

## Source correspondence

* Sections 4.3.1–4.3.2 of `arXiv:2610.34755` (`\label{sec:GC-DG-subcell-equivalent}`,
  `\eqref{eq:GC-DG-conservative-residual-x}`–`\eqref{eq:GC-DG-Y-prefix}`,
  `\eqref{eq:GC-DG-RRG-factorization}`–`\eqref{eq:GC-DG-J-RRG-data}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts

local notation "NodalField" => fun N ↦ Fin (N + 1) → Fin (N + 1) → ReducedGPRState
local notation "Mat3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Vec3" => Fin 3 → ℝ

/-! ### 1. Conservative SBP Prefix-Flux Telescoping -/

section ConservativePrefixSubcell

/-- General 1D quadrature-integrated flux-differencing residual `\mathcal{R}_i^H` over a real
module `E`. -/
noncomputable def consResidual1D {α E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (f : α → E) (fStar : α → α → E) (fHatL fHatR : E) (u : Fin (N + 1) → α)
    (i : Fin (N + 1)) : E :=
  (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N i m • fStar (u i) (u m)) +
    (if i = Fin.last N then fHatR - f (u (Fin.last N)) else 0) -
    (if i = 0 then fHatL - f (u 0) else 0)

/-- Definitional equation for `consResidual1D`. -/
theorem consResidual1D_def {α E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (f : α → E) (fStar : α → α → E) (fHatL fHatR : E) (u : Fin (N + 1) → α)
    (i : Fin (N + 1)) :
    consResidual1D N f fStar fHatL fHatR u i =
      (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N i m • fStar (u i) (u m)) +
        (if i = Fin.last N then fHatR - f (u (Fin.last N)) else 0) -
        (if i = 0 then fHatL - f (u 0) else 0) := rfl

/-- General 1D skew-symmetric conservative residual formed from `sbpSkew N` and boundary fluxes
`fHatL`, `fHatR`. -/
noncomputable def consSkewResidual1D {α E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (fStar : α → α → E) (fHatL fHatR : E) (u : Fin (N + 1) → α) (i : Fin (N + 1)) : E :=
  (∑ m : Fin (N + 1), sbpSkew N i m • fStar (u i) (u m)) -
    (if i = 0 then fHatL else 0) + (if i = Fin.last N then fHatR else 0)

/-- Definitional equation for `consSkewResidual1D`. -/
theorem consSkewResidual1D_def {α E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (fStar : α → α → E) (fHatL fHatR : E) (u : Fin (N + 1) → α) (i : Fin (N + 1)) :
    consSkewResidual1D N fStar fHatL fHatR u i =
      (∑ m : Fin (N + 1), sbpSkew N i m • fStar (u i) (u m)) -
        (if i = 0 then fHatL else 0) + (if i = Fin.last N then fHatR else 0) := rfl

/-- General 1D high-order conservative prefix subcell flux at interface `r : Fin (N + 2)`. -/
noncomputable def consPrefixFlux {α E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (fStar : α → α → E) (fHatL fHatR : E) (u : Fin (N + 1) → α) (r : Fin (N + 2)) : E :=
  if r = 0 then fHatL
  else if r = Fin.last (N + 1) then fHatR
  else ∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < r.1),
    ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m)

/-- Definitional equation for `consPrefixFlux`. -/
theorem consPrefixFlux_def {α E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (fStar : α → α → E) (fHatL fHatR : E) (u : Fin (N + 1) → α) (r : Fin (N + 2)) :
    consPrefixFlux N fStar fHatL fHatR u r =
      if r = 0 then fHatL
      else if r = Fin.last (N + 1) then fHatR
      else ∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < r.1),
        ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m) := rfl

/-- Evaluation of `consPrefixFlux` at the left boundary `r = 0`. -/
@[simp]
theorem consPrefixFlux_zero {α E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (fStar : α → α → E) (fHatL fHatR : E) (u : Fin (N + 1) → α) :
    consPrefixFlux N fStar fHatL fHatR u 0 = fHatL := by simp [consPrefixFlux_def]

/-- Evaluation of `consPrefixFlux` at the right boundary `r = Fin.last (N + 1)`. -/
@[simp]
theorem consPrefixFlux_last {α E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (fStar : α → α → E) (fHatL fHatR : E) (u : Fin (N + 1) → α) :
    consPrefixFlux N fStar fHatL fHatR u (Fin.last (N + 1)) = fHatR := by
  have hne : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  simp [consPrefixFlux_def, hne]

/-- Prefix sum over `l.1 < 1` on `Fin (N + 1)` equals evaluation at `0`. -/
theorem fin_prefix_sum_zero {M : Type*} [AddCommMonoid M] (N : ℕ) (g : Fin (N + 1) → M) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < 1), g l) = g 0 := by
  have hflt : Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < 1) = {0} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Fin.ext (Nat.lt_one_iff.mp h), fun h ↦ h ▸ Nat.zero_lt_one⟩
  rw [hflt, Finset.sum_singleton]

/-- One-step difference of `Fin (N + 1)` prefix sums equals `g i`. -/
theorem fin_prefix_sum_step {M : Type*} [AddCommGroup M] (N : ℕ)
    (g : Fin (N + 1) → M) (i : Fin (N + 1)) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < i.1 + 1), g l) -
      (∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < i.1), g l) = g i := by
  have hins : Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < i.1 + 1) =
      insert i (Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < i.1)) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hl ↦ (Nat.lt_succ_iff_lt_or_eq.mp hl).elim Or.inr (fun heq ↦ Or.inl (Fin.ext heq)),
      by rintro (rfl | hlt) <;> omega⟩
  have hnotmem : i ∉ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < i.1) := by simp
  rw [hins, Finset.sum_insert hnotmem, add_sub_cancel_right]

/-- Prefix sum over `l.1 < N` on `Fin (N + 1)` equals `-g (Fin.last N)` when the full sum is `0`. -/
theorem fin_prefix_sum_last {M : Type*} [AddCommGroup M] (N : ℕ)
    (g : Fin (N + 1) → M) (hfull : (∑ l : Fin (N + 1), g l) = 0) :
    (∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < N), g l) = -g (Fin.last N) := by
  have herase : Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < N) =
      Finset.univ.erase (Fin.last N) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h hlast ↦ by subst hlast; simp at h,
      fun h ↦ lt_of_le_of_ne (Nat.le_of_lt_succ l.2) fun hv ↦ h (Fin.ext hv)⟩
  rw [herase]
  have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin (N + 1))) g
    (Finset.mem_univ (Fin.last N))
  rw [hfull] at hadd; exact eq_neg_of_add_eq_zero_right hadd

/-- **General 1D conservative skew & prefix-flux telescoping theorem**: for `1 ≤ N` and any
symmetric consistent two-point flux `fStar`, `consResidual1D` equals `consSkewResidual1D` and
telescopes as the interface difference of `consPrefixFlux`. -/
theorem consPrefixFlux_sub_eq {α E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (hN : 1 ≤ N) {f : α → E} {fStar : α → α → E}
    (hsym : ∀ a b, fStar a b = fStar b a) (hcons : ∀ a, fStar a a = f a)
    (fHatL fHatR : E) (u : Fin (N + 1) → α) (i : Fin (N + 1)) :
    consResidual1D N f fStar fHatL fHatR u i = consSkewResidual1D N fStar fHatL fHatR u i ∧
    consPrefixFlux N fStar fHatL fHatR u (Fin.succ i) -
        consPrefixFlux N fStar fHatL fHatR u (Fin.castSucc i) =
      consResidual1D N f fStar fHatL fHatR u i := by
  have h2Q := (sbp_identities_gll hN).2.2.2.1
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have hskew_eq : consResidual1D N f fStar fHatL fHatR u i =
      consSkewResidual1D N fStar fHatL fHatR u i := by
    rw [consResidual1D_def, consSkewResidual1D_def]
    have hsplit : (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N i m • fStar (u i) (u m)) =
        (∑ m : Fin (N + 1), sbpSkew N i m • fStar (u i) (u m)) +
          (∑ m : Fin (N + 1), sbpBoundaryOp (N + 1) i m • fStar (u i) (u m)) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have him := congr_fun (congr_fun h2Q i) m
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at him
      rw [← smul_assoc, smul_eq_mul, him, add_smul]
    rw [hsplit, sum_sbpBoundaryOp_smul hN (fun a b ↦ fStar (u a) (u b)) i, hcons, hcons]
    by_cases hi0 : i = 0
    · subst hi0; simp [h0_ne_last]; abel
    · by_cases hiN : i = Fin.last N
      · subst hiN; simp [h0_ne_last.symm]
      · simp [hi0, hiN]
  refine ⟨hskew_eq, ?_⟩
  rw [hskew_eq, consSkewResidual1D_def]
  have hfull : (∑ l : Fin (N + 1), ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m)) = 0 :=
    sum_sbpSkew_symm_eq_zero N (fun l m ↦ fStar (u l) (u m)) (fun l m ↦ hsym (u l) (u m))
  by_cases hi0 : i = 0
  · subst hi0
    have hs_ne0 : (Fin.succ (0 : Fin (N + 1)) : Fin (N + 2)) ≠ 0 := Fin.succ_ne_zero 0
    have hs_nelast : (Fin.succ (0 : Fin (N + 1)) : Fin (N + 2)) ≠ Fin.last (N + 1) := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    have hsucc : consPrefixFlux N fStar fHatL fHatR u (Fin.succ 0) =
        ∑ m : Fin (N + 1), sbpSkew N 0 m • fStar (u 0) (u m) := by
      simp only [consPrefixFlux_def, hs_ne0, hs_nelast, ↓reduceIte, Fin.val_succ, Fin.val_zero,
        zero_add]
      exact fin_prefix_sum_zero N (fun l ↦ ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m))
    have hcast : (Fin.castSucc (0 : Fin (N + 1)) : Fin (N + 2)) = 0 := rfl
    rw [hsucc, hcast, consPrefixFlux_zero]; simp [h0_ne_last]
  · by_cases hiN : i = Fin.last N
    · subst hiN
      have hsucc : (Fin.succ (Fin.last N) : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp
      have hc_ne0 : (Fin.castSucc (Fin.last N) : Fin (N + 2)) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have hc_nelast : (Fin.castSucc (Fin.last N) : Fin (N + 2)) ≠ Fin.last (N + 1) := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      have hcast_eq : consPrefixFlux N fStar fHatL fHatR u (Fin.castSucc (Fin.last N)) =
          -∑ m : Fin (N + 1), sbpSkew N (Fin.last N) m • fStar (u (Fin.last N)) (u m) := by
        simp only [consPrefixFlux_def, hc_ne0, hc_nelast, ↓reduceIte, Fin.val_castSucc,
          Fin.val_last]
        exact fin_prefix_sum_last N _ hfull
      rw [hsucc, consPrefixFlux_last, hcast_eq, sub_neg_eq_add]; simp [h0_ne_last.symm, add_comm]
    · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      have hi_lt : i.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hiN (Fin.ext h)
      have hs_ne0 : (Fin.succ i : Fin (N + 2)) ≠ 0 := Fin.succ_ne_zero i
      have hs_nelast : (Fin.succ i : Fin (N + 2)) ≠ Fin.last (N + 1) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have hc_ne0 : (Fin.castSucc i : Fin (N + 2)) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have hc_nelast : (Fin.castSucc i : Fin (N + 2)) ≠ Fin.last (N + 1) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      simp only [consPrefixFlux_def, hs_ne0, hs_nelast, hc_ne0, hc_nelast, ↓reduceIte,
        Fin.val_succ, Fin.val_castSucc, hi0, hiN, sub_zero, add_zero]
      exact fin_prefix_sum_step N _ i

end ConservativePrefixSubcell

/-! ### 2. Nonconservative RRG Directed Subcell Fluctuations -/

section NonconservativeRRGSubcell

/-- General 1D Rueda-Ramírez–Gassner (RRG) directed interface quantity `\mathfrak{G}_{Z,(k,\cdot)}`
seen by receiving node `k : Fin (N + 1)` at subcell interface `r : Fin (N + 2)`. -/
noncomputable def rrgInterfaceG {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : ℕ) (fPhys : α → E) (fStar : α → α → E)
    (phiLoc : α → F →ₗ[ℝ] E) (phiSym : α → α → F) (bdryPlus0 bdryMinusLast : E)
    (u : Fin (N + 1) → α) (k : Fin (N + 1)) (r : Fin (N + 2)) : E :=
  if r = 0 then fPhys (u 0) - bdryPlus0
  else if r = Fin.last (N + 1) then fPhys (u (Fin.last N)) + bdryMinusLast
  else
    (∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < r.1),
      ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m)) +
      phiLoc (u k) (∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < r.1),
        ∑ m : Fin (N + 1), sbpSkew N l m • phiSym (u l) (u m))

/-- Definitional equation for `rrgInterfaceG`. -/
theorem rrgInterfaceG_def {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : ℕ) (fPhys : α → E) (fStar : α → α → E)
    (phiLoc : α → F →ₗ[ℝ] E) (phiSym : α → α → F) (bdryPlus0 bdryMinusLast : E)
    (u : Fin (N + 1) → α) (k : Fin (N + 1)) (r : Fin (N + 2)) :
    rrgInterfaceG N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k r =
      if r = 0 then fPhys (u 0) - bdryPlus0
      else if r = Fin.last (N + 1) then fPhys (u (Fin.last N)) + bdryMinusLast
      else
        (∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < r.1),
          ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m)) +
          phiLoc (u k) (∑ l ∈ Finset.univ.filter (fun l : Fin (N + 1) ↦ l.1 < r.1),
            ∑ m : Fin (N + 1), sbpSkew N l m • phiSym (u l) (u m)) := rfl

/-- Left-interface (`k - 1/2`) directed RRG fluctuation. -/
noncomputable def rrgFluctPlus {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : ℕ) (fPhys : α → E) (fStar : α → α → E)
    (phiLoc : α → F →ₗ[ℝ] E) (phiSym : α → α → F) (bdryPlus0 bdryMinusLast : E)
    (u : Fin (N + 1) → α) (k : Fin (N + 1)) : E :=
  fPhys (u k) -
    rrgInterfaceG N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k (Fin.castSucc k)

/-- Definitional equation for `rrgFluctPlus`. -/
theorem rrgFluctPlus_def {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : ℕ) (fPhys : α → E) (fStar : α → α → E)
    (phiLoc : α → F →ₗ[ℝ] E) (phiSym : α → α → F) (bdryPlus0 bdryMinusLast : E)
    (u : Fin (N + 1) → α) (k : Fin (N + 1)) :
    rrgFluctPlus N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k =
      fPhys (u k) -
        rrgInterfaceG N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k (Fin.castSucc k) :=
  rfl

/-- Right-interface (`k + 1/2`) directed RRG fluctuation. -/
noncomputable def rrgFluctMinus {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : ℕ) (fPhys : α → E) (fStar : α → α → E)
    (phiLoc : α → F →ₗ[ℝ] E) (phiSym : α → α → F) (bdryPlus0 bdryMinusLast : E)
    (u : Fin (N + 1) → α) (k : Fin (N + 1)) : E :=
  rrgInterfaceG N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k (Fin.succ k) - fPhys (u k)

/-- Definitional equation for `rrgFluctMinus`. -/
theorem rrgFluctMinus_def {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : ℕ) (fPhys : α → E) (fStar : α → α → E)
    (phiLoc : α → F →ₗ[ℝ] E) (phiSym : α → α → F) (bdryPlus0 bdryMinusLast : E)
    (u : Fin (N + 1) → α) (k : Fin (N + 1)) :
    rrgFluctMinus N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k =
      rrgInterfaceG N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k (Fin.succ k) -
        fPhys (u k) := rfl

/-- Boundary evaluation of `rrgFluctPlus` at `k = 0`. -/
@[simp] theorem rrgFluctPlus_zero {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : ℕ) (fPhys : α → E) (fStar : α → α → E)
    (phiLoc : α → F →ₗ[ℝ] E) (phiSym : α → α → F) (bdryPlus0 bdryMinusLast : E)
    (u : Fin (N + 1) → α) :
    rrgFluctPlus N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u 0 = bdryPlus0 := by
  have hcast : (Fin.castSucc (0 : Fin (N + 1)) : Fin (N + 2)) = 0 := rfl
  simp [rrgFluctPlus_def, rrgInterfaceG_def, hcast]

/-- Boundary evaluation of `rrgFluctMinus` at `k = Fin.last N`. -/
@[simp] theorem rrgFluctMinus_last {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (N : ℕ) (fPhys : α → E) (fStar : α → α → E)
    (phiLoc : α → F →ₗ[ℝ] E) (phiSym : α → α → F) (bdryPlus0 bdryMinusLast : E)
    (u : Fin (N + 1) → α) :
    rrgFluctMinus N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u (Fin.last N) =
      bdryMinusLast := by
  have hsucc : (Fin.succ (Fin.last N) : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp
  have hne : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; simp at hv
  simp [rrgFluctMinus_def, rrgInterfaceG_def, hsucc, hne]

/-- **General 1D RRG nonconservative telescoping identity**: whenever a two-point volume fluctuation
`fluctVol` admits a local-times-symmetric decomposition `fStar + phiLoc(phiSym) - fPhys` with
symmetric `fStar` and `phiSym`, the directed RRG fluctuations `rrgFluctPlus` and `rrgFluctMinus`
sum at every node `k` to the strong-form SBP volume sum plus Kronecker boundary terms. -/
theorem rrgFluctPlus_add_rrgFluctMinus_eq {α E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {N : ℕ} (hN : 1 ≤ N)
    {fPhys : α → E} {fStar : α → α → E} {phiLoc : α → F →ₗ[ℝ] E} {phiSym : α → α → F}
    {fluctVol : α → α → E}
    (hFsym : ∀ a b, fStar a b = fStar b a) (hPsym : ∀ a b, phiSym a b = phiSym b a)
    (hdecomp : ∀ a b, fluctVol a b = fStar a b + phiLoc a (phiSym a b) - fPhys a)
    (hcons : ∀ a, fStar a a + phiLoc a (phiSym a a) = fPhys a)
    (bdryPlus0 bdryMinusLast : E) (u : Fin (N + 1) → α) (k : Fin (N + 1)) :
    rrgFluctPlus N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k +
        rrgFluctMinus N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k =
      (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m • fluctVol (u k) (u m)) +
        (if k = 0 then bdryPlus0 else 0) + (if k = Fin.last N then bdryMinusLast else 0) := by
  have h2Q := (sbp_identities_gll hN).2.2.2.1
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  have htele : rrgFluctPlus N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k +
        rrgFluctMinus N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k =
      rrgInterfaceG N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k (Fin.succ k) -
        rrgInterfaceG N fPhys fStar phiLoc phiSym bdryPlus0 bdryMinusLast u k (Fin.castSucc k) := by
    rw [rrgFluctPlus_def, rrgFluctMinus_def]; abel
  rw [htele]
  have hfullF : (∑ l : Fin (N + 1), ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m)) = 0 :=
    sum_sbpSkew_symm_eq_zero N (fun l m ↦ fStar (u l) (u m)) (fun l m ↦ hFsym (u l) (u m))
  have hfullP : (∑ l : Fin (N + 1), ∑ m : Fin (N + 1), sbpSkew N l m • phiSym (u l) (u m)) = 0 :=
    sum_sbpSkew_symm_eq_zero N (fun l m ↦ phiSym (u l) (u m)) (fun l m ↦ hPsym (u l) (u m))
  have hvol_rw : (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m • fluctVol (u k) (u m)) =
      (∑ m : Fin (N + 1), sbpSkew N k m • fStar (u k) (u m)) +
        phiLoc (u k) (∑ m : Fin (N + 1), sbpSkew N k m • phiSym (u k) (u m)) -
        (if k = 0 then fPhys (u 0) else 0) +
        (if k = Fin.last N then fPhys (u (Fin.last N)) else 0) := by
    have hdrop : (∑ m : Fin (N + 1), sbpStiffness N k m • fluctVol (u k) (u m)) =
        ∑ m : Fin (N + 1), sbpStiffness N k m •
          (fStar (u k) (u m) + phiLoc (u k) (phiSym (u k) (u m))) := by
      simp_rw [hdecomp, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        sum_sbpStiffness_row N k, zero_smul, sub_zero]
    have hsplit : (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m •
          (fStar (u k) (u m) + phiLoc (u k) (phiSym (u k) (u m)))) =
        (∑ m : Fin (N + 1), sbpSkew N k m •
          (fStar (u k) (u m) + phiLoc (u k) (phiSym (u k) (u m)))) +
        (∑ m : Fin (N + 1), sbpBoundaryOp (N + 1) k m •
          (fStar (u k) (u m) + phiLoc (u k) (phiSym (u k) (u m)))) := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hkm := congr_fun (congr_fun h2Q k) m
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at hkm
      rw [← smul_assoc, smul_eq_mul, hkm, add_smul]
    have hskew_lin : (∑ m : Fin (N + 1), sbpSkew N k m •
          (fStar (u k) (u m) + phiLoc (u k) (phiSym (u k) (u m)))) =
        (∑ m : Fin (N + 1), sbpSkew N k m • fStar (u k) (u m)) +
          phiLoc (u k) (∑ m : Fin (N + 1), sbpSkew N k m • phiSym (u k) (u m)) := by
      simp_rw [smul_add, Finset.sum_add_distrib]; congr 1; rw [map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ (map_smul (phiLoc (u k)) _ _).symm
    rw [hdrop, hsplit, hskew_lin,
      sum_sbpBoundaryOp_smul hN (fun a b ↦ fStar (u a) (u b) + phiLoc (u a) (phiSym (u a) (u b))) k,
      hcons, hcons]; abel
  rw [hvol_rw]
  by_cases hk0 : k = 0
  · subst hk0
    have hs_ne0 : (Fin.succ (0 : Fin (N + 1)) : Fin (N + 2)) ≠ 0 := Fin.succ_ne_zero 0
    have hs_nelast : (Fin.succ (0 : Fin (N + 1)) : Fin (N + 2)) ≠ Fin.last (N + 1) := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    have hcast : (Fin.castSucc (0 : Fin (N + 1)) : Fin (N + 2)) = 0 := rfl
    rw [rrgInterfaceG_def, rrgInterfaceG_def]
    simp only [hs_ne0, hs_nelast, hcast, ↓reduceIte, Fin.val_succ, Fin.val_zero, zero_add,
      h0_ne_last, add_zero]
    rw [fin_prefix_sum_zero N (fun l ↦ ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m)),
      fin_prefix_sum_zero N (fun l ↦ ∑ m : Fin (N + 1), sbpSkew N l m • phiSym (u l) (u m))]; abel
  · by_cases hkN : k = Fin.last N
    · subst hkN
      have hsucc : (Fin.succ (Fin.last N) : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp
      have hlast_ne0 : (Fin.last (N + 1) : Fin (N + 2)) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      have hc_ne0 : (Fin.castSucc (Fin.last N) : Fin (N + 2)) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have hc_nelast : (Fin.castSucc (Fin.last N) : Fin (N + 2)) ≠ Fin.last (N + 1) := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      rw [rrgInterfaceG_def, rrgInterfaceG_def]
      simp only [hsucc, hlast_ne0, hc_ne0, hc_nelast, ↓reduceIte, Fin.val_castSucc, Fin.val_last,
        h0_ne_last.symm]
      rw [fin_prefix_sum_last N _ hfullF, fin_prefix_sum_last N _ hfullP, map_neg]; abel
    · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      have hk_lt : k.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ k.2) fun h ↦ hkN (Fin.ext h)
      have hs_ne0 : (Fin.succ k : Fin (N + 2)) ≠ 0 := Fin.succ_ne_zero k
      have hs_nelast : (Fin.succ k : Fin (N + 2)) ≠ Fin.last (N + 1) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have hc_ne0 : (Fin.castSucc k : Fin (N + 2)) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      have hc_nelast : (Fin.castSucc k : Fin (N + 2)) ≠ Fin.last (N + 1) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      rw [rrgInterfaceG_def, rrgInterfaceG_def]
      simp only [hs_ne0, hs_nelast, hc_ne0, hc_nelast, ↓reduceIte, Fin.val_succ, Fin.val_castSucc,
        hk0, hkN, sub_zero, add_zero]
      have hdiffF := fin_prefix_sum_step N
        (fun l ↦ ∑ m : Fin (N + 1), sbpSkew N l m • fStar (u l) (u m)) k
      have hdiffP := congrArg (phiLoc (u k))
        (fin_prefix_sum_step N (fun l ↦ ∑ m : Fin (N + 1), sbpSkew N l m • phiSym (u l) (u m)) k)
      rw [map_sub] at hdiffP; rw [← hdiffF, ← hdiffP]; abel

end NonconservativeRRGSubcell

/-! ### 3. Two-Dimensional Conservative `Y` and `ρ` Prefix Subcell Fluxes -/

section ConservativeSubcell

private theorem smul_two_sbpStiffness_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) (g : Fin (N + 1) → E) :
    (lam / gllRefWeights N k) • ((2 : ℝ) • ∑ m : Fin (N + 1), sbpStiffness N k m • g m) =
      (2 * lam) • ∑ m : Fin (N + 1), gllDiffMatrix N k m • g m := by
  have hω : gllRefWeights N k ≠ 0 := (gllRefWeights_pos hN k).ne'
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sbpStiffness_apply, smul_smul, smul_smul, smul_smul]; congr 1; field_simp [hω]

private theorem sbp_cons_residual_eq_prefix_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : ℝ) {N : ℕ} (hN : 1 ≤ N) (f : ReducedGPRState → E)
    (fStar : ReducedGPRState → ReducedGPRState → E)
    (hsym : ∀ a b, fStar a b = fStar b a) (hcons : ∀ a, fStar a a = f a)
    (fHatL fHatR : E) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    -(2 * lam) • (∑ m : Fin (N + 1), gllDiffMatrix N k m • fStar (u k) (u m)) +
        (lam / gllRefWeights N k) • (if k = 0 then fHatL - f (u 0) else 0) -
        (lam / gllRefWeights N k) • (if k = Fin.last N then fHatR - f (u (Fin.last N)) else 0) =
      -(lam / gllRefWeights N k) • (consPrefixFlux N fStar fHatL fHatR u (Fin.succ k) -
          consPrefixFlux N fStar fHatL fHatR u (Fin.castSucc k)) := by
  rw [(consPrefixFlux_sub_eq hN hsym hcons fHatL fHatR u k).2, consResidual1D_def]
  have hvol := smul_two_sbpStiffness_eq lam hN k (fun m ↦ fStar (u k) (u m))
  simp only [neg_smul, smul_add, smul_sub, hvol]; abel

/-- High-order `x`-direction conservative subcell flux `\overline F_{Y,r,j}^{H,x}`. -/
noncomputable def consSubcellFluxYX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (r : Fin (N + 2)) (j : Fin (N + 1)) : ConsBlock :=
  consPrefixFlux N (fun UL UR ↦ centralYFlux C UL UR cartesianBasisVec1)
    (gcfvYFlux C (tr.lfLeft j) (tr.uLeft j) (U 0 j) cartesianBasisVec1)
    (gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1) (U · j) r

/-- Definitional equation for `consSubcellFluxYX`. -/
theorem consSubcellFluxYX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N) (U : NodalField N)
    (r : Fin (N + 2)) (j : Fin (N + 1)) :
    consSubcellFluxYX C N tr U r j =
      consPrefixFlux N (fun UL UR ↦ centralYFlux C UL UR cartesianBasisVec1)
        (gcfvYFlux C (tr.lfLeft j) (tr.uLeft j) (U 0 j) cartesianBasisVec1)
        (gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1)
        (U · j) r := rfl

/-- High-order `y`-direction conservative subcell flux `\overline F_{Y,i,r}^{H,y}`. -/
noncomputable def consSubcellFluxYY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i : Fin (N + 1)) (r : Fin (N + 2)) : ConsBlock :=
  consPrefixFlux N (fun UL UR ↦ centralYFlux C UL UR cartesianBasisVec2)
    (gcfvYFlux C (tr.lfBottom i) (tr.uBottom i) (U i 0) cartesianBasisVec2)
    (gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2) (U i) r

/-- Definitional equation for `consSubcellFluxYY`. -/
theorem consSubcellFluxYY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N) (U : NodalField N)
    (i : Fin (N + 1)) (r : Fin (N + 2)) :
    consSubcellFluxYY C N tr U i r =
      consPrefixFlux N (fun UL UR ↦ centralYFlux C UL UR cartesianBasisVec2)
        (gcfvYFlux C (tr.lfBottom i) (tr.uBottom i) (U i 0) cartesianBasisVec2)
        (gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2) (U i) r := rfl

/-- High-order `x`-direction induced density subcell flux `\overline F_{\rho,r,j}^{H,x}`. -/
noncomputable def consSubcellFluxRhoX (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N) (U : NodalField N)
    (r : Fin (N + 2)) (j : Fin (N + 1)) : ℝ :=
  consPrefixFlux N (fun UL UR ↦ centralMassFlux ρ₀ UL UR cartesianBasisVec1)
    (gcfvDensityFlux ρ₀ (tr.lfLeft j) (tr.uLeft j) (U 0 j) cartesianBasisVec1)
    (gcfvDensityFlux ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1)
    (U · j) r

/-- Definitional equation for `consSubcellFluxRhoX`. -/
theorem consSubcellFluxRhoX_def (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N) (U : NodalField N)
    (r : Fin (N + 2)) (j : Fin (N + 1)) :
    consSubcellFluxRhoX ρ₀ N tr U r j =
      consPrefixFlux N (fun UL UR ↦ centralMassFlux ρ₀ UL UR cartesianBasisVec1)
        (gcfvDensityFlux ρ₀ (tr.lfLeft j) (tr.uLeft j) (U 0 j) cartesianBasisVec1)
        (gcfvDensityFlux ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1)
        (U · j) r := rfl

/-- High-order `y`-direction induced density subcell flux `\overline F_{\rho,i,r}^{H,y}`. -/
noncomputable def consSubcellFluxRhoY (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N) (U : NodalField N)
    (i : Fin (N + 1)) (r : Fin (N + 2)) : ℝ :=
  consPrefixFlux N (fun UL UR ↦ centralMassFlux ρ₀ UL UR cartesianBasisVec2)
    (gcfvDensityFlux ρ₀ (tr.lfBottom i) (tr.uBottom i) (U i 0) cartesianBasisVec2)
    (gcfvDensityFlux ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2) (U i) r

/-- Definitional equation for `consSubcellFluxRhoY`. -/
theorem consSubcellFluxRhoY_def (ρ₀ : ℝ) (N : ℕ) (tr : ElementFaceTraces N) (U : NodalField N)
    (i : Fin (N + 1)) (r : Fin (N + 2)) :
    consSubcellFluxRhoY ρ₀ N tr U i r =
      consPrefixFlux N (fun UL UR ↦ centralMassFlux ρ₀ UL UR cartesianBasisVec2)
        (gcfvDensityFlux ρ₀ (tr.lfBottom i) (tr.uBottom i) (U i 0) cartesianBasisVec2)
        (gcfvDensityFlux ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2)
        (U i) r := rfl

/-- **Exact conservative `Y`-block subcell rewrite**: for `1 ≤ N`, `(gcdgRHS ...).Y` equals the
negative subcell finite-volume divergence of `consSubcellFluxYX` and `consSubcellFluxYY`. -/
theorem gcdgRHS_Y_eq_subcell (C : GPRClosure) (K : CartesianElement2D) {N : ℕ} (hN : 1 ≤ N)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) :
    (gcdgRHS C K N tr U i j).Y =
      -(K.lambdaX / gllRefWeights N i) • (consSubcellFluxYX C N tr U (Fin.succ i) j -
          consSubcellFluxYX C N tr U (Fin.castSucc i) j) -
        (K.lambdaY / gllRefWeights N j) • (consSubcellFluxYY C N tr U i (Fin.succ j) -
          consSubcellFluxYY C N tr U i (Fin.castSucc j)) := by
  have hx := sbp_cons_residual_eq_prefix_sub K.lambdaX hN
    (fun V ↦ C.physFluxY V cartesianBasisVec1) (fun a b ↦ centralYFlux C a b cartesianBasisVec1)
    (fun a b ↦ centralYFlux_swap C b a cartesianBasisVec1)
    (fun a ↦ centralYFlux_self C a cartesianBasisVec1)
    (gcfvYFlux C (tr.lfLeft j) (tr.uLeft j) (U 0 j) cartesianBasisVec1)
    (gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1) (U · j) i
  have hy := sbp_cons_residual_eq_prefix_sub K.lambdaY hN
    (fun V ↦ C.physFluxY V cartesianBasisVec2) (fun a b ↦ centralYFlux C a b cartesianBasisVec2)
    (fun a b ↦ centralYFlux_swap C b a cartesianBasisVec2)
    (fun a ↦ centralYFlux_self C a cartesianBasisVec2)
    (gcfvYFlux C (tr.lfBottom i) (tr.uBottom i) (U i 0) cartesianBasisVec2)
    (gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2) (U i) j
  have hneg : ∀ (p : Prop) [Decidable p] lf U₀ U₁ (n : Vec3),
      (if p then gcfvYFlux C lf U₀ U₁ (-n) - C.physFluxY U₀ (-n) else 0) =
      -(if p then gcfvYFlux C lf U₁ U₀ n - C.physFluxY U₀ n else 0) := fun _ _ _ _ _ _ ↦ by
    split_ifs
    · rw [gcfvYFlux_neg_normal_eq, GPRClosure.physFluxY_neg_normal]; abel
    · simp
  simp_rw [gcdgRHS_Y_eq, consSubcellFluxYX_def, consSubcellFluxYY_def,
    sub_eq_add_neg (-(K.lambdaX / gllRefWeights N i) • _), ← neg_smul, ← hx, ← hy,
    hneg (i = 0), hneg (j = 0)]
  simp only [neg_smul, smul_neg, smul_add]; abel

/-- **Exact conservative subcell rewrite of `gcdgDensitySpatialOp`**: for `1 ≤ N`, the nodal
induced density operator equals the subcell difference of `consSubcellFluxRhoX` and
`consSubcellFluxRhoY`. -/
theorem gcdgDensitySpatialOp_eq_subcell (ρ₀ : ℝ) (K : CartesianElement2D) {N : ℕ} (hN : 1 ≤ N)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) :
    gcdgDensitySpatialOp ρ₀ K N tr U i j =
      -(K.lambdaX / gllRefWeights N i) * (consSubcellFluxRhoX ρ₀ N tr U (Fin.succ i) j -
          consSubcellFluxRhoX ρ₀ N tr U (Fin.castSucc i) j) -
        (K.lambdaY / gllRefWeights N j) * (consSubcellFluxRhoY ρ₀ N tr U i (Fin.succ j) -
          consSubcellFluxRhoY ρ₀ N tr U i (Fin.castSucc j)) := by
  have hx := sbp_cons_residual_eq_prefix_sub K.lambdaX hN
    (fun V ↦ physMassFlux ρ₀ V cartesianBasisVec1)
    (fun a b ↦ centralMassFlux ρ₀ a b cartesianBasisVec1)
    (fun a b ↦ centralMassFlux_swap ρ₀ b a cartesianBasisVec1)
    (fun a ↦ centralMassFlux_self ρ₀ a cartesianBasisVec1)
    (gcfvDensityFlux ρ₀ (tr.lfLeft j) (tr.uLeft j) (U 0 j) cartesianBasisVec1)
    (gcfvDensityFlux ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1)
    (U · j) i
  have hy := sbp_cons_residual_eq_prefix_sub K.lambdaY hN
    (fun V ↦ physMassFlux ρ₀ V cartesianBasisVec2)
    (fun a b ↦ centralMassFlux ρ₀ a b cartesianBasisVec2)
    (fun a b ↦ centralMassFlux_swap ρ₀ b a cartesianBasisVec2)
    (fun a ↦ centralMassFlux_self ρ₀ a cartesianBasisVec2)
    (gcfvDensityFlux ρ₀ (tr.lfBottom i) (tr.uBottom i) (U i 0) cartesianBasisVec2)
    (gcfvDensityFlux ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2) (U i) j
  have hneg : ∀ (p : Prop) [Decidable p] lf U₀ U₁ (n : Vec3),
      (if p then gcfvDensityFlux ρ₀ lf U₀ U₁ (-n) - physMassFlux ρ₀ U₀ (-n) else 0) =
      -(if p then gcfvDensityFlux ρ₀ lf U₁ U₀ n - physMassFlux ρ₀ U₀ n else 0) :=
    fun _ _ _ _ _ _ ↦ by
      split_ifs
      · rw [gcfvDensityFlux_neg_normal_eq, physMassFlux_neg_normal]; ring
      · simp
  simp only [smul_eq_mul] at hx hy
  simp_rw [gcdgDensitySpatialOp_def, gcdgDensitySAT_def, consSubcellFluxRhoX_def,
    consSubcellFluxRhoY_def, sub_eq_add_neg (-(K.lambdaX / gllRefWeights N i) * _), ← neg_mul,
    ← hx, ← hy, hneg (i = 0), hneg (j = 0)]; ring

end ConservativeSubcell

/-! ### 4. Endpoint Local-Times-Symmetric Factorization and `J`-Block RRG Subcell Form -/

section EndpointRRGAndJSubcell

/-- Symmetric two-point conservative thermal-impulse flux
`F_J^\star = \overline v_n \overline J + \overline T n`. -/
noncomputable def twoPtFluxJ (C : GPRClosure) (UL UR : ReducedGPRState) (n : Vec3) : Vec3 :=
  avgNormalVel C.ρ₀ UL UR n • stateAvg UL.J UR.J +
    arithAvg (C.temperature UL) (C.temperature UR) • n

/-- Definitional equation for `twoPtFluxJ`. -/
theorem twoPtFluxJ_def (C : GPRClosure) (UL UR : ReducedGPRState) (n : Vec3) :
    twoPtFluxJ C UL UR n =
      avgNormalVel C.ρ₀ UL UR n • stateAvg UL.J UR.J +
        arithAvg (C.temperature UL) (C.temperature UR) • n := rfl

/-- Receiving-state linear operator `\mathcal{C}_J(J, n)(z) = (J \cdot z) n - (n \cdot z) J`. -/
noncomputable def locOpJ (U : ReducedGPRState) (n : Vec3) : Vec3 →ₗ[ℝ] Vec3 where
  toFun z := (U.J ⬝ᵥ z) • n - (n ⬝ᵥ z) • U.J
  map_add' _ _ := by
    ext r; simp only [dotProduct_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  map_smul' _ _ := by
    ext r; simp only [dotProduct_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Definitional equation for `locOpJ`. -/
theorem locOpJ_def (U : ReducedGPRState) (n z : Vec3) :
    locOpJ U n z = (U.J ⬝ᵥ z) • n - (n ⬝ᵥ z) • U.J := rfl

@[simp] theorem locOpJ_apply (U : ReducedGPRState) (n z : Vec3) :
    locOpJ U n z = (U.J ⬝ᵥ z) • n - (n ⬝ᵥ z) • U.J := rfl

/-- Symmetric two-point arithmetic-mean velocity `\Phi^{\mathrm{sym}} = \overline v`. -/
noncomputable def twoPtSymVel (ρ₀ : ℝ) (UL UR : ReducedGPRState) : Vec3 :=
  stateAvg (recoveredVelocity ρ₀ UL) (recoveredVelocity ρ₀ UR)

/-- Definitional equation for `twoPtSymVel`. -/
theorem twoPtSymVel_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) :
    twoPtSymVel ρ₀ UL UR = stateAvg (recoveredVelocity ρ₀ UL) (recoveredVelocity ρ₀ UR) := rfl

/-- Symmetric two-point conservative distortion flux `F_A^\star = \overline v_n \overline A`. -/
noncomputable def twoPtFluxA (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Vec3) : Mat3 :=
  avgNormalVel ρ₀ UL UR n • stateAvg UL.A UR.A

/-- Definitional equation for `twoPtFluxA`. -/
theorem twoPtFluxA_def (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Vec3) :
    twoPtFluxA ρ₀ UL UR n = avgNormalVel ρ₀ UL UR n • stateAvg UL.A UR.A := rfl

/-- Receiving-state linear operator `\mathcal{C}_A(A, n)(z) = (A z) \otimes n - (n \cdot z) A`. -/
noncomputable def locOpA (U : ReducedGPRState) (n : Vec3) : Vec3 →ₗ[ℝ] Mat3 where
  toFun z := vecOuter (U.A *ᵥ z) n - (n ⬝ᵥ z) • U.A
  map_add' _ _ := by
    ext r s; simp only [Matrix.mulVec_add, dotProduct_add, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, vecOuter_apply, Pi.add_apply, smul_eq_mul]; ring
  map_smul' _ _ := by
    ext r s; simp only [Matrix.mulVec_smul, dotProduct_smul, Matrix.sub_apply, Matrix.smul_apply,
      vecOuter_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Definitional equation for `locOpA`. -/
theorem locOpA_def (U : ReducedGPRState) (n z : Vec3) :
    locOpA U n z = vecOuter (U.A *ᵥ z) n - (n ⬝ᵥ z) • U.A := rfl

@[simp] theorem locOpA_apply (U : ReducedGPRState) (n z : Vec3) :
    locOpA U n z = vecOuter (U.A *ᵥ z) n - (n ⬝ᵥ z) • U.A := rfl

/-- **Endpoint-allocation local-times-symmetric factorization**: both `baselineFluctJMinus` and
`baselineFluctAMinus` decompose into symmetric two-point fluxes plus receiving-state linear
operators evaluated on `twoPtSymVel`. -/
theorem rem_G_endpoint_subcell (C : GPRClosure) (UL UR : ReducedGPRState) (n : Vec3) :
    (twoPtFluxJ C UL UR n = twoPtFluxJ C UR UL n ∧
      twoPtSymVel C.ρ₀ UL UR = twoPtSymVel C.ρ₀ UR UL ∧
      baselineFluctJMinus C UL UR n =
        twoPtFluxJ C UL UR n + locOpJ UL n (twoPtSymVel C.ρ₀ UL UR) - C.physFluxJ UL n ∧
      twoPtFluxJ C UL UL n + locOpJ UL n (twoPtSymVel C.ρ₀ UL UL) = C.physFluxJ UL n) ∧
    (twoPtFluxA C.ρ₀ UL UR n = twoPtFluxA C.ρ₀ UR UL n ∧
      baselineFluctAMinus C.ρ₀ UL UR n =
        twoPtFluxA C.ρ₀ UL UR n + locOpA UL n (twoPtSymVel C.ρ₀ UL UR) -
          normalDistortionFlux UL.A (recoveredVelocity C.ρ₀ UL) n ∧
      twoPtFluxA C.ρ₀ UL UL n + locOpA UL n (twoPtSymVel C.ρ₀ UL UL) =
        normalDistortionFlux UL.A (recoveredVelocity C.ρ₀ UL) n) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext r; simp only [twoPtFluxJ, avgNormalVel_swap, stateAvg_def, arithAvg_def, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; ring
  · ext r; simp only [twoPtSymVel, stateAvg_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · ext r; simp only [baselineFluctJMinus_def, twoPtFluxJ, locOpJ_apply, twoPtSymVel,
      GPRClosure.physFluxJ_def, avgNormalVel_def, normalVel_def, stateAvg_def, arithAvg_def,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]; ring
  · ext r; simp only [twoPtFluxJ, locOpJ_apply, twoPtSymVel, GPRClosure.physFluxJ_def,
      avgNormalVel_def, normalVel_def, stateAvg_def, arithAvg_def, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three]; ring
  · ext r s; simp only [twoPtFluxA, avgNormalVel_swap, stateAvg_def, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  · ext r s; simp only [baselineFluctAMinus_def, twoPtFluxA, locOpA_apply, twoPtSymVel,
      normalDistortionFlux_apply, avgNormalVel_def, normalVel_def, stateAvg_def, arithAvg_def,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, vecOuter_apply, Matrix.mulVec,
      dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  · ext r s; simp only [twoPtFluxA, locOpA_apply, twoPtSymVel, normalDistortionFlux_apply,
      avgNormalVel_def, normalVel_def, stateAvg_def, arithAvg_def, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, vecOuter_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring

/-- General 1D left-interface (`k - 1/2`) RRG thermal-impulse fluctuation. -/
noncomputable def fluctJPlus1D (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ)
    (uL uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    Vec3 :=
  rrgFluctPlus N (fun V ↦ C.physFluxJ V n) (fun UL UR ↦ twoPtFluxJ C UL UR n) (fun V ↦ locOpJ V n)
    (twoPtSymVel C.ρ₀) (gcfvFluctMinus C lfL (u 0) uL (-n)).J
    (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).J u k

/-- Definitional equation for `fluctJPlus1D`. -/
theorem fluctJPlus1D_def (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ)
    (uL uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    fluctJPlus1D C N lfL lfR uL uR n u k =
      rrgFluctPlus N (fun V ↦ C.physFluxJ V n) (fun UL UR ↦ twoPtFluxJ C UL UR n)
        (fun V ↦ locOpJ V n) (twoPtSymVel C.ρ₀) (gcfvFluctMinus C lfL (u 0) uL (-n)).J
        (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).J u k := rfl

/-- General 1D right-interface (`k + 1/2`) RRG thermal-impulse fluctuation. -/
noncomputable def fluctJMinus1D (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ)
    (uL uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    Vec3 :=
  rrgFluctMinus N (fun V ↦ C.physFluxJ V n) (fun UL UR ↦ twoPtFluxJ C UL UR n) (fun V ↦ locOpJ V n)
    (twoPtSymVel C.ρ₀) (gcfvFluctMinus C lfL (u 0) uL (-n)).J
    (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).J u k

/-- Definitional equation for `fluctJMinus1D`. -/
theorem fluctJMinus1D_def (C : GPRClosure) (N : ℕ) (lfL lfR : ℝ)
    (uL uR : ReducedGPRState) (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) (k : Fin (N + 1)) :
    fluctJMinus1D C N lfL lfR uL uR n u k =
      rrgFluctMinus N (fun V ↦ C.physFluxJ V n) (fun UL UR ↦ twoPtFluxJ C UL UR n)
        (fun V ↦ locOpJ V n) (twoPtSymVel C.ρ₀) (gcfvFluctMinus C lfL (u 0) uL (-n)).J
        (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).J u k := rfl

/-- Left-interface (`i - 1/2`) thermal-impulse subcell fluctuation in the `x`-direction. -/
noncomputable def subcellFluctJPlusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  fluctJPlus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
    cartesianBasisVec1 (U · j) i

/-- Definitional equation for `subcellFluctJPlusX`. -/
theorem subcellFluctJPlusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    subcellFluctJPlusX C N tr U i j =
      fluctJPlus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
        cartesianBasisVec1 (U · j) i := rfl

/-- Right-interface (`i + 1/2`) thermal-impulse subcell fluctuation in the `x`-direction. -/
noncomputable def subcellFluctJMinusX (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  fluctJMinus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
    cartesianBasisVec1 (U · j) i

/-- Definitional equation for `subcellFluctJMinusX`. -/
theorem subcellFluctJMinusX_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    subcellFluctJMinusX C N tr U i j =
      fluctJMinus1D C N (tr.lfLeft j) (tr.lfRight j) (tr.uLeft j) (tr.uRight j)
        cartesianBasisVec1 (U · j) i := rfl

/-- Bottom-interface (`j - 1/2`) thermal-impulse subcell fluctuation in the `y`-direction. -/
noncomputable def subcellFluctJPlusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  fluctJPlus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
    cartesianBasisVec2 (U i) j

/-- Definitional equation for `subcellFluctJPlusY`. -/
theorem subcellFluctJPlusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    subcellFluctJPlusY C N tr U i j =
      fluctJPlus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
        cartesianBasisVec2 (U i) j := rfl

/-- Top-interface (`j + 1/2`) thermal-impulse subcell fluctuation in the `y`-direction. -/
noncomputable def subcellFluctJMinusY (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) : Vec3 :=
  fluctJMinus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
    cartesianBasisVec2 (U i) j

/-- Definitional equation for `subcellFluctJMinusY`. -/
theorem subcellFluctJMinusY_def (C : GPRClosure) (N : ℕ) (tr : ElementFaceTraces N)
    (U : NodalField N) (i j : Fin (N + 1)) :
    subcellFluctJMinusY C N tr U i j =
      fluctJMinus1D C N (tr.lfBottom i) (tr.lfTop i) (tr.uBottom i) (tr.uTop i)
        cartesianBasisVec2 (U i) j := rfl

/-- **Exact `J`-block RRG subcell equivalence**: for `1 ≤ N`, `(gcdgSpatialOp ...).J` equals the
subcell fluctuation sum of `subcellFluctJPlusX/MinusX` and `subcellFluctJPlusY/MinusY`. -/
theorem gcdgSpatialOp_J_eq_subcell (C : GPRClosure) (K : CartesianElement2D) {N : ℕ} (hN : 1 ≤ N)
    (tr : ElementFaceTraces N) (U : NodalField N) (i j : Fin (N + 1)) :
    (gcdgSpatialOp C K N tr U i j).J =
      -(K.lambdaX / gllRefWeights N i) •
          (subcellFluctJPlusX C N tr U i j + subcellFluctJMinusX C N tr U i j) -
        (K.lambdaY / gllRefWeights N j) •
          (subcellFluctJPlusY C N tr U i j + subcellFluctJMinusY C N tr U i j) := by
  have h1d : ∀ lfL lfR uL uR (n : Vec3) (u : Fin (N + 1) → ReducedGPRState) k,
      fluctJPlus1D C N lfL lfR uL uR n u k + fluctJMinus1D C N lfL lfR uL uR n u k =
        (2 : ℝ) • (∑ m : Fin (N + 1), sbpStiffness N k m • baselineFluctJMinus C (u k) (u m) n) +
          (if k = 0 then (gcfvFluctMinus C lfL (u 0) uL (-n)).J else 0) +
          (if k = Fin.last N then (gcfvFluctMinus C lfR (u (Fin.last N)) uR n).J else 0) :=
    fun lfL lfR uL uR n u k ↦ rrgFluctPlus_add_rrgFluctMinus_eq hN
      (fun a b ↦ (rem_G_endpoint_subcell C a b n).1.1)
      (fun a b ↦ (rem_G_endpoint_subcell C a b n).1.2.1)
      (fun a b ↦ (rem_G_endpoint_subcell C a b n).1.2.2.1)
      (fun a ↦ (rem_G_endpoint_subcell C a a n).1.2.2.2) _ _ u k
  rw [subcellFluctJPlusX, subcellFluctJMinusX, subcellFluctJPlusY, subcellFluctJMinusY,
    h1d _ _ _ _ cartesianBasisVec1 (U · j) i, h1d _ _ _ _ cartesianBasisVec2 (U i) j,
    gcdgSpatialOp_def]
  simp only [ReducedGPRState.neg_J, ReducedGPRState.add_J, ReducedGPRState.smul_J,
    ReducedGPRState.sum_J, gcVolumePairMinus_def]
  have hvolX := smul_two_sbpStiffness_eq K.lambdaX hN i
    (fun m ↦ baselineFluctJMinus C (U i j) (U m j) cartesianBasisVec1)
  have hvolY := smul_two_sbpStiffness_eq K.lambdaY hN j
    (fun m ↦ baselineFluctJMinus C (U i j) (U i m) cartesianBasisVec2)
  have hif : ∀ (p : Prop) [Decidable p] (x : ReducedGPRState),
      (if p then x else 0).J = if p then x.J else 0 := fun _ _ _ ↦ by split_ifs <;> rfl
  simp_rw [hif]; simp only [neg_smul, smul_add, hvolX, hvolY]; abel

end EndpointRRGAndJSubcell

end Papers.arxiv_2610_34755

