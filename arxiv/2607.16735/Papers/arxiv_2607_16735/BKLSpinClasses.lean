module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Gaudreault, "Approximate
   thermodynamics of the two-dimensional Ising model in an external magnetic field",
   arXiv:2607.16735 (v1), https://arxiv.org/abs/2607.16735v1, DOI:
   https://doi.org/10.1088/1751-8121/adcd32. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.IsingGlauber

/-!
# BKL Spin-Flip Energy Differences and 1D / 2D Spin-Class Classification

Single-site spin-flip energy differences $\Delta E(\omega, v)$, Boltzmann weight ratios,
coordination-$d$ BKL spin classes (`Fin (2 * (d + 1))`), neighbor coupling matrices, and the
periodic 1D chain ($d = 2$, $6$ classes, Table S1) and 2D square torus ($d = 4$, $10$ classes,
Table I) transition energy tables for `arXiv:2607.16735v1` (`manuscript_v6.0.tex`).

## Main declarations

- `isingFlipEnergyDiff`, `isingFlipEnergyDiff_eq`, `isingFlipEnergyDiff_of_isSymm`,
  `isingBoltzmannWeight_isingFlipSite`, `isingGlauberFlipRate_eq_inv_one_add_exp`.
- `bklClassEquiv`, `bklFlipClass`, `bklClassEnergyDiff`, `bklSiteUpCount`, `bklSiteClass`,
  `neighborCouplingMatrix`, `isFerromagnetic_neighborCouplingMatrix`,
  `isingHamiltonian_neighborCouplingMatrix`, `isingFlipEnergyDiff_neighborCouplingMatrix`.
- `bkl1DNeighbor`, `isingFlipEnergyDiff_bkl1D`, `bklClassEnergyDiff_two_0`..`5`,
  `bkl2DNeighbor`, `isingFlipEnergyDiff_bkl2D`, `bklClassEnergyDiff_four_0`..`9`,
  `isingFlipEnergyDiff_bkl2D_fin_one`.

## Source correspondence

In `manuscript_v6.0.tex`: Section IV (`\label{sec:simulation}`,
`lines 373–387`), Table I (`\label{tab:transition}`, `lines 600–629`), Supplementary Material
(`lines 863–875`), and Table S1 (`\label{tab:transition_1D}`, `lines 938–964`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16735

open ProbabilityTheory Finset Matrix MeasureTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Single-site spin-flip energy differences and Boltzmann weight ratios -/

section SpinFlipEnergy

private lemma isingSpin_isingFlipSite_same {V : Type*} [DecidableEq V] (ω : V → Bool) (v : V) :
    isingSpin (isingFlipSite ω v v) = -isingSpin (ω v) := by
  rw [isingFlipSite_same, isingSpin_not]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Energy change $\Delta E(\omega, v) = H_{J, h}(\omega^v) - H_{J, h}(\omega)$ induced by flipping
the Ising spin at site $v \in V$. -/
noncomputable def isingFlipEnergyDiff (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) (v : V) : ℝ :=
  isingHamiltonian J h (isingFlipSite ω v) - isingHamiltonian J h ω
theorem isingFlipEnergyDiff_def (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) (v : V) :
    isingFlipEnergyDiff J h ω v =
      isingHamiltonian J h (isingFlipSite ω v) - isingHamiltonian J h ω := rfl
@[simp, grind =] theorem isingFlipEnergyDiff_isingFlipSite (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) (v : V) :
    isingFlipEnergyDiff J h (isingFlipSite ω v) v = -isingFlipEnergyDiff J h ω v := by
  rw [isingFlipEnergyDiff_def, isingFlipEnergyDiff_def, isingFlipSite_isingFlipSite]; ring

/-- Exact single-site spin-flip energy formula for an arbitrary coupling matrix $J \in
\mathbb{R}^{V \times V}$ (requiring neither symmetry nor zero diagonal) and arbitrary field $h$:
$\Delta E(\omega, v) = s(\omega_v)\bigl(\sum_{u \ne v} (J_{v, u} + J_{u, v}) s(\omega_u) +
2 h_v\bigr)$. -/
theorem isingFlipEnergyDiff_eq (J : Matrix V V ℝ) (h : V → ℝ) (ω : V → Bool) (v : V) :
    isingFlipEnergyDiff J h ω v =
      isingSpin (ω v) *
        (∑ u ∈ Finset.univ.erase v, (J v u + J u v) * isingSpin (ω u) + 2 * h v) := by
  rw [isingFlipEnergyDiff_def, isingHamiltonian_def, isingHamiltonian_def]
  have hfield : (∑ i : V, h i * isingSpin (isingFlipSite ω v i)) -
      (∑ i : V, h i * isingSpin (ω i)) = -2 * h v * isingSpin (ω v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hrest : ∑ i ∈ Finset.univ.erase v,
        (h i * isingSpin (isingFlipSite ω v i) - h i * isingSpin (ω i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [isingFlipSite_ne ω (Finset.ne_of_mem_erase hi), sub_self]
    rw [hrest, add_zero, isingSpin_isingFlipSite_same]; ring
  have hquad : (∑ i : V, ∑ j : V, J i j * isingSpin (isingFlipSite ω v i) *
        isingSpin (isingFlipSite ω v j)) -
      (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) =
      -2 * isingSpin (ω v) * ∑ u ∈ Finset.univ.erase v, (J v u + J u v) * isingSpin (ω u) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hrow_v : (∑ j : V, J v j * isingSpin (isingFlipSite ω v v) *
          isingSpin (isingFlipSite ω v j)) - (∑ j : V, J v j * isingSpin (ω v) * isingSpin (ω j)) =
        -2 * isingSpin (ω v) * ∑ u ∈ Finset.univ.erase v, J v u * isingSpin (ω u) := by
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hdiag : J v v * isingSpin (isingFlipSite ω v v) * isingSpin (isingFlipSite ω v v) -
          J v v * isingSpin (ω v) * isingSpin (ω v) = 0 := by
        rw [isingSpin_isingFlipSite_same]; ring
      rw [hdiag, zero_add, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        rw [isingSpin_isingFlipSite_same, isingFlipSite_ne ω (Finset.ne_of_mem_erase hu)]; ring
    have hrows_ne : ∑ i ∈ Finset.univ.erase v,
        ((∑ j : V, J i j * isingSpin (isingFlipSite ω v i) * isingSpin (isingFlipSite ω v j)) -
          (∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j))) =
        -2 * isingSpin (ω v) * ∑ u ∈ Finset.univ.erase v, J u v * isingSpin (ω u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiv : i ≠ v := Finset.ne_of_mem_erase hi
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
      have hinner : ∑ j ∈ Finset.univ.erase v,
          (J i j * isingSpin (isingFlipSite ω v i) * isingSpin (isingFlipSite ω v j) -
            J i j * isingSpin (ω i) * isingSpin (ω j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [isingFlipSite_ne ω hiv, isingFlipSite_ne ω (Finset.ne_of_mem_erase hj), sub_self]
      rw [hinner, add_zero, isingFlipSite_ne ω hiv, isingSpin_isingFlipSite_same]; ring
    rw [hrow_v, hrows_ne, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- For any symmetric coupling matrix $J$ (`J.IsSymm`), flipping site $v$ changes the Hamiltonian
by $\Delta E(\omega, v) = 2 s(\omega_v)\bigl(\sum_{u \ne v} J_{v, u} s(\omega_u) + h_v\bigr)$. -/
theorem isingFlipEnergyDiff_of_isSymm {J : Matrix V V ℝ} (hJ : J.IsSymm) (h : V → ℝ)
    (ω : V → Bool) (v : V) :
    isingFlipEnergyDiff J h ω v =
      2 * isingSpin (ω v) * (∑ u ∈ Finset.univ.erase v, J v u * isingSpin (ω u) + h v) := by
  rw [isingFlipEnergyDiff_eq]
  have hsymm : ∑ u ∈ Finset.univ.erase v, (J v u + J u v) * isingSpin (ω u) =
      2 * ∑ u ∈ Finset.univ.erase v, J v u * isingSpin (ω u) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hJ.apply v u]; ring
  rw [hsymm]; ring

/-- Uniform-field specialization of `isingFlipEnergyDiff_of_isSymm` for $h_u \equiv H$. -/
theorem isingFlipEnergyDiff_const_field_of_isSymm {J : Matrix V V ℝ} (hJ : J.IsSymm) (H : ℝ)
    (ω : V → Bool) (v : V) :
    isingFlipEnergyDiff J (fun _ ↦ H) ω v =
      2 * isingSpin (ω v) * (∑ u ∈ Finset.univ.erase v, J v u * isingSpin (ω u) + H) :=
  isingFlipEnergyDiff_of_isSymm hJ (fun _ ↦ H) ω v

/-- Boltzmann weight transformation under a single-site spin flip:
$w(\omega^v) = w(\omega) \exp(-\beta \Delta E(\omega, v))$. -/
theorem isingBoltzmannWeight_isingFlipSite (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) (v : V) :
    isingBoltzmannWeight β J h (isingFlipSite ω v) =
      isingBoltzmannWeight β J h ω * Real.exp (-β * isingFlipEnergyDiff J h ω v) := by
  rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add, isingFlipEnergyDiff_def]
  congr 1; ring

/-- Exact Boltzmann weight ratio $w(\omega^v) / w(\omega) = \exp(-\beta \Delta E(\omega, v))$. -/
theorem isingBoltzmannWeight_div_self (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) (v : V) :
    isingBoltzmannWeight β J h (isingFlipSite ω v) / isingBoltzmannWeight β J h ω =
      Real.exp (-β * isingFlipEnergyDiff J h ω v) := by
  rw [isingBoltzmannWeight_isingFlipSite,
    mul_div_cancel_left₀ _ (isingBoltzmannWeight_pos β J h ω).ne']

/-- The heat-bath Glauber flip rate `isingGlauberFlipRate` depends on $\omega$ and $v$ purely
through $\Delta E(\omega, v)$:
$c_{\beta, J, h}(\omega, v) = (1 + \exp(\beta \Delta E(\omega, v)))^{-1}$. -/
theorem isingGlauberFlipRate_eq_inv_one_add_exp (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ)
    (ω : V → Bool) (v : V) :
    isingGlauberFlipRate β J h ω v =
      1 / (1 + Real.exp (β * isingFlipEnergyDiff J h ω v)) := by
  rw [isingGlauberFlipRate_def, isingBoltzmannWeight_isingFlipSite]
  have hw : 0 < isingBoltzmannWeight β J h ω := isingBoltzmannWeight_pos β J h ω
  have hexp : Real.exp (-β * isingFlipEnergyDiff J h ω v) =
      (Real.exp (β * isingFlipEnergyDiff J h ω v))⁻¹ := by
    rw [show -β * isingFlipEnergyDiff J h ω v = -(β * isingFlipEnergyDiff J h ω v) by ring,
      Real.exp_neg]
  rw [hexp, div_eq_div_iff (by positivity) (by positivity)]
  field_simp; ring

end SpinFlipEnergy

/-! ### 2. Coordination-$d$ BKL spin classes and 1D / 2D tables -/

section BKLSpinClasses

/-- Canonical bijection between local spin-environment pairs `(b, m) : Bool × Fin (d + 1)`
(center spin $b$ and count $m \in \{0, \dots, d\}$ of $+1$ neighbors, ordered from $m = d$ down to
$m = 0$) and the $2(d + 1)$ BKL spin classes `Fin (2 * (d + 1))` ($6$ classes for $d = 2$, $10$
classes for $d = 4$). -/
def bklClassEquiv (d : ℕ) : Bool × Fin (d + 1) ≃ Fin (2 * (d + 1)) where
  toFun p := if p.1 then ⟨d - p.2.val, by omega⟩ else ⟨(d + 1) + (d - p.2.val), by omega⟩
  invFun c := if h : c.val < d + 1 then (true, ⟨d - c.val, by omega⟩)
    else (false, ⟨d - (c.val - (d + 1)), by omega⟩)
  left_inv := fun ⟨b, m⟩ ↦ by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, show ¬ ((d + 1) + (d - m.val) < d + 1) by omega,
        ↓reduceDIte, Prod.mk.injEq, true_and]; ext; dsimp; omega
    · simp only [↓reduceIte, show d - m.val < d + 1 by omega, ↓reduceDIte, Prod.mk.injEq,
        true_and]; ext; dsimp; omega
  right_inv c := by
    by_cases hc : c.val < d + 1 <;>
      simp only [hc, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] <;> (ext; dsimp; omega)
@[simp, grind =] theorem val_bklClassEquiv (d : ℕ) (b : Bool) (m : Fin (d + 1)) :
    (bklClassEquiv d (b, m)).val = if b then d - m.val else (d + 1) + (d - m.val) := by
  cases b <;> rfl
theorem bklClassEquiv_symm_apply (d : ℕ) (c : Fin (2 * (d + 1))) :
    (bklClassEquiv d).symm c = if h : c.val < d + 1 then (true, ⟨d - c.val, by omega⟩)
      else (false, ⟨d - (c.val - (d + 1)), by omega⟩) := rfl

/-- Involution on `Fin (2 * (d + 1))` induced by flipping the center spin `(b, m) ↦ (!b, m)`. -/
def bklFlipClass (d : ℕ) : Fin (2 * (d + 1)) ≃ Fin (2 * (d + 1)) where
  toFun c := bklClassEquiv d (!((bklClassEquiv d).symm c).1, ((bklClassEquiv d).symm c).2)
  invFun c := bklClassEquiv d (!((bklClassEquiv d).symm c).1, ((bklClassEquiv d).symm c).2)
  left_inv c := by simp
  right_inv c := by simp
@[simp, grind =] theorem bklFlipClass_bklClassEquiv (d : ℕ) (b : Bool) (m : Fin (d + 1)) :
    bklFlipClass d (bklClassEquiv d (b, m)) = bklClassEquiv d (!b, m) := by simp [bklFlipClass]
@[simp, grind =] theorem bklFlipClass_bklFlipClass (d : ℕ) (c : Fin (2 * (d + 1))) :
    bklFlipClass d (bklFlipClass d c) = c := (bklFlipClass d).symm_apply_apply c

/-- Spin-flip transition energy $\Delta E_c = 2 s(b_c)((2 m_c - d) J + H)$ of class $c$. -/
def bklClassEnergyDiff (d : ℕ) (J H : ℝ) (c : Fin (2 * (d + 1))) : ℝ :=
  let p := (bklClassEquiv d).symm c; 2 * isingSpin p.1 * (((2 * (p.2.val : ℝ) - (d : ℝ)) * J) + H)
theorem bklClassEnergyDiff_def (d : ℕ) (J H : ℝ) (c : Fin (2 * (d + 1))) :
    bklClassEnergyDiff d J H c = 2 * isingSpin ((bklClassEquiv d).symm c).1 *
      (((2 * (((bklClassEquiv d).symm c).2.val : ℝ) - (d : ℝ)) * J) + H) := rfl
@[simp, grind =] theorem bklClassEnergyDiff_bklClassEquiv (d : ℕ) (J H : ℝ) (b : Bool)
    (m : Fin (d + 1)) : bklClassEnergyDiff d J H (bklClassEquiv d (b, m)) =
      2 * isingSpin b * (((2 * (m.val : ℝ) - (d : ℝ)) * J) + H) := by simp [bklClassEnergyDiff_def]
@[simp, grind =] theorem bklClassEnergyDiff_bklFlipClass (d : ℕ) (J H : ℝ)
    (c : Fin (2 * (d + 1))) :
    bklClassEnergyDiff d J H (bklFlipClass d c) = -bklClassEnergyDiff d J H c := by
  obtain ⟨⟨b, m⟩, rfl⟩ := (bklClassEquiv d).surjective c
  simp only [bklFlipClass_bklClassEquiv, bklClassEnergyDiff_bklClassEquiv, isingSpin_not]; ring

/-- Number of $+1$ (`true`) neighbor slots of site $v \in V$ under `nbr : V → Fin d → V`. -/
def bklSiteUpCount {V : Type*} {d : ℕ} (nbr : V → Fin d → V) (ω : V → Bool) (v : V) : Fin (d + 1) :=
  ⟨(Finset.univ.filter fun k : Fin d ↦ ω (nbr v k) = true).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin d))⟩
@[simp, grind =] theorem val_bklSiteUpCount {V : Type*} {d : ℕ} (nbr : V → Fin d → V)
    (ω : V → Bool) (v : V) : (bklSiteUpCount nbr ω v).val =
      (Finset.univ.filter fun k : Fin d ↦ ω (nbr v k) = true).card := rfl

/-- When `nbr v` is injective, `bklSiteUpCount` equals the vertex cardinality of $+1$ neighbors. -/
theorem val_bklSiteUpCount_eq_card_filter_image {V : Type*} [DecidableEq V] {d : ℕ}
    {nbr : V → Fin d → V} {v : V} (hinj : Function.Injective (nbr v)) (ω : V → Bool) :
    (bklSiteUpCount nbr ω v).val =
      ((Finset.univ.image (nbr v)).filter fun u ↦ ω u = true).card := by
  rw [val_bklSiteUpCount, Finset.filter_image, Finset.card_image_of_injective _ hinj]

/-- BKL spin class of site $v \in V$ in configuration $\omega$, valued in `Fin (2 * (d + 1))`. -/
def bklSiteClass {V : Type*} {d : ℕ} (nbr : V → Fin d → V) (ω : V → Bool) (v : V) :
    Fin (2 * (d + 1)) := bklClassEquiv d (ω v, bklSiteUpCount nbr ω v)
theorem bklSiteClass_def {V : Type*} {d : ℕ} (nbr : V → Fin d → V) (ω : V → Bool) (v : V) :
    bklSiteClass nbr ω v = bklClassEquiv d (ω v, bklSiteUpCount nbr ω v) := rfl
@[simp, grind =] theorem bklClassEquiv_symm_bklSiteClass {V : Type*} {d : ℕ}
    (nbr : V → Fin d → V) (ω : V → Bool) (v : V) :
    (bklClassEquiv d).symm (bklSiteClass nbr ω v) = (ω v, bklSiteUpCount nbr ω v) :=
  (bklClassEquiv d).symm_apply_apply _

/-- If site $v$ has no self-loops (`∀ k, nbr v k ≠ v`), flipping site $v$ leaves its $+1$ neighbor
count invariant and maps its class to `bklFlipClass d (bklSiteClass nbr ω v)`. -/
theorem bklSiteClass_isingFlipSite_self {V : Type*} [DecidableEq V] {d : ℕ}
    {nbr : V → Fin d → V} {v : V} (hloop : ∀ k : Fin d, nbr v k ≠ v) (ω : V → Bool) :
    bklSiteClass nbr (isingFlipSite ω v) v = bklFlipClass d (bklSiteClass nbr ω v) := by
  have hcnt : bklSiteUpCount nbr (isingFlipSite ω v) v = bklSiteUpCount nbr ω v := by
    ext; simp only [val_bklSiteUpCount]; congr 1; ext k; simp [isingFlipSite_ne ω (hloop k)]
  rw [bklSiteClass_def, bklSiteClass_def, isingFlipSite_same, hcnt, bklFlipClass_bklClassEquiv]

/-- **Locality of BKL class updates**: flipping site $v$ leaves `bklSiteClass nbr ω u` unchanged at
every site $u \ne v$ for which $v$ is not among the $d$ neighbors of $u$. -/
theorem bklSiteClass_isingFlipSite_of_not_adj {V : Type*} [DecidableEq V] {d : ℕ}
    (nbr : V → Fin d → V) (ω : V → Bool) {u v : V} (huv : u ≠ v)
    (hnbr : ∀ k : Fin d, nbr u k ≠ v) :
    bklSiteClass nbr (isingFlipSite ω v) u = bklSiteClass nbr ω u := by
  rw [bklSiteClass_def, bklSiteClass_def, isingFlipSite_ne ω huv]
  congr 2; ext; simp only [val_bklSiteUpCount]; congr 1; ext k; simp [isingFlipSite_ne ω (hnbr k)]

/-- Sum of `isingSpin` over the $d$ neighbor slots of $v$ expressed via `bklSiteUpCount`:
$\sum_{k \in \mathrm{Fin}\, d} s(\omega(\mathrm{nbr}(v, k))) = 2 m - d$. -/
theorem sum_isingSpin_neighbors {V : Type*} {d : ℕ} (nbr : V → Fin d → V) (ω : V → Bool) (v : V) :
    (∑ k : Fin d, isingSpin (ω (nbr v k))) =
      2 * ((bklSiteUpCount nbr ω v).val : ℝ) - (d : ℝ) := by
  set posSet := Finset.univ.filter fun k : Fin d ↦ ω (nbr v k) = true
  set negSet := Finset.univ.filter fun k : Fin d ↦ ¬ ω (nbr v k) = true
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
    (fun k : Fin d ↦ ω (nbr v k) = true) (fun k : Fin d ↦ isingSpin (ω (nbr v k)))).symm
  have hpos : ∑ k ∈ posSet, isingSpin (ω (nbr v k)) = (posSet.card : ℝ) :=
    (Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, isingSpin_true]).trans
      (by simp)
  have hneg : ∑ k ∈ negSet, isingSpin (ω (nbr v k)) = -(negSet.card : ℝ) :=
    (Finset.sum_congr rfl fun k hk ↦ by
      rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hk).2, isingSpin_false]).trans (by simp)
  have hcard_nat : posSet.card + negSet.card = d := by
    simpa [posSet, negSet] using Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin d)) (fun k : Fin d ↦ ω (nbr v k) = true) (fun _ ↦ (1 : ℕ))
  have hcard : (posSet.card : ℝ) + (negSet.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard_nat
  rw [hsplit, hpos, hneg, val_bklSiteUpCount]; linarith

/-- Coupling matrix $C_{u, w} = \sum_{k \in \mathrm{Fin}\, d} J \mathbf{1}_{\mathrm{nbr}(u, k) = w}$
generated by a $d$-neighbor map `nbr : V → Fin d → V` with isotropic bond strength $J$. -/
def neighborCouplingMatrix {V : Type*} [DecidableEq V] {d : ℕ} (nbr : V → Fin d → V) (J : ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun u w ↦ ∑ k : Fin d, if nbr u k = w then J else 0
theorem neighborCouplingMatrix_def {V : Type*} [DecidableEq V] {d : ℕ} (nbr : V → Fin d → V)
    (J : ℝ) :
    neighborCouplingMatrix nbr J =
      Matrix.of fun u w ↦ ∑ k : Fin d, if nbr u k = w then J else 0 := rfl
@[simp, grind =] theorem neighborCouplingMatrix_apply {V : Type*} [DecidableEq V] {d : ℕ}
    (nbr : V → Fin d → V) (J : ℝ) (u w : V) :
    neighborCouplingMatrix nbr J u w = ∑ k : Fin d, if nbr u k = w then J else 0 := rfl
@[simp, grind =] theorem neighborCouplingMatrix_zero {V : Type*} [DecidableEq V] {d : ℕ}
    (nbr : V → Fin d → V) : neighborCouplingMatrix nbr 0 = 0 := by ext u w; simp

/-- Whenever $J \ge 0$, `neighborCouplingMatrix nbr J` is ferromagnetic. -/
theorem isFerromagnetic_neighborCouplingMatrix {V : Type*} [DecidableEq V] {d : ℕ}
    (nbr : V → Fin d → V) {J : ℝ} (hJ : 0 ≤ J) :
    IsFerromagnetic (neighborCouplingMatrix nbr J) := by
  rw [isFerromagnetic_iff]; intro u w _; rw [neighborCouplingMatrix_apply]
  exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> linarith

/-- Explicit evaluation of `isingHamiltonian (neighborCouplingMatrix nbr J) (fun _ ↦ H) ω` as a
sum over directed neighbor incidences:
$H(\omega) = -\frac{J}{2}\sum_{v \in V}\sum_{k \in \mathrm{Fin}\, d} s(\omega_v)
s(\omega(\mathrm{nbr}(v, k))) - H \sum_{v \in V} s(\omega_v)$. -/
theorem isingHamiltonian_neighborCouplingMatrix {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (nbr : V → Fin d → V) (J H : ℝ) (ω : V → Bool) :
    isingHamiltonian (neighborCouplingMatrix nbr J) (fun _ ↦ H) ω =
      -(J / 2) * (∑ v : V, ∑ k : Fin d, isingSpin (ω v) * isingSpin (ω (nbr v k))) -
        H * ∑ v : V, isingSpin (ω v) := by
  rw [isingHamiltonian_def, ← Finset.mul_sum]
  have hquad : (∑ v : V, ∑ w : V, neighborCouplingMatrix nbr J v w *
        isingSpin (ω v) * isingSpin (ω w)) =
      J * ∑ v : V, ∑ k : Fin d, isingSpin (ω v) * isingSpin (ω (nbr v k)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [neighborCouplingMatrix_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hite : (∑ w : V, (if nbr v k = w then J else 0) * isingSpin (ω v) * isingSpin (ω w)) =
        ∑ w : V, if nbr v k = w then J * isingSpin (ω v) * isingSpin (ω w) else 0 :=
      Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
    rw [hite, Finset.sum_ite_eq]; simp [mul_assoc]
  rw [hquad]; ring

/-- For **any** symmetric coupling matrix $C \in \mathbb{R}^{V \times V}$ whose off-diagonal entries
from $v$ agree with `neighborCouplingMatrix nbr J` at a loop-free site $v$ (`∀ k, nbr v k ≠ v`),
the spin-flip energy difference at $v$ equals `bklClassEnergyDiff d J H (bklSiteClass nbr ω v)`. -/
theorem isingFlipEnergyDiff_eq_bklClassEnergyDiff_of_offDiag {V : Type*} [Fintype V]
    [DecidableEq V] {d : ℕ} {C : Matrix V V ℝ} (hC : C.IsSymm) {nbr : V → Fin d → V} {J : ℝ}
    {v : V} (hloop : ∀ k : Fin d, nbr v k ≠ v)
    (hoff : ∀ u : V, u ≠ v → C v u = ∑ k : Fin d, if nbr v k = u then J else 0)
    (H : ℝ) (ω : V → Bool) :
    isingFlipEnergyDiff C (fun _ ↦ H) ω v = bklClassEnergyDiff d J H (bklSiteClass nbr ω v) := by
  rw [isingFlipEnergyDiff_const_field_of_isSymm hC, bklSiteClass_def,
    bklClassEnergyDiff_bklClassEquiv, ← sum_isingSpin_neighbors]
  have hsum : ∑ u ∈ Finset.univ.erase v, C v u * isingSpin (ω u) =
      (∑ k : Fin d, isingSpin (ω (nbr v k))) * J := by
    calc ∑ u ∈ Finset.univ.erase v, C v u * isingSpin (ω u)
        = ∑ u ∈ Finset.univ.erase v,
            (∑ k : Fin d, if nbr v k = u then J else 0) * isingSpin (ω u) :=
          Finset.sum_congr rfl fun u hu ↦ by rw [hoff u (Finset.ne_of_mem_erase hu)]
      _ = ∑ k : Fin d, ∑ u ∈ Finset.univ.erase v,
            (if nbr v k = u then J * isingSpin (ω u) else 0) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
      _ = (∑ k : Fin d, isingSpin (ω (nbr v k))) * J := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hmem : nbr v k ∈ Finset.univ.erase v :=
            Finset.mem_erase.mpr ⟨hloop k, Finset.mem_univ _⟩
          rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ (h hmem).elim, mul_comm]
  rw [hsum]

/-- When `neighborCouplingMatrix nbr J` is symmetric and site $v$ has no self-loops, the spin-flip
energy difference at $v$ equals `bklClassEnergyDiff d J H (bklSiteClass nbr ω v)`. -/
theorem isingFlipEnergyDiff_neighborCouplingMatrix {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {nbr : V → Fin d → V} {J : ℝ} (hJ : (neighborCouplingMatrix nbr J).IsSymm) {v : V}
    (hloop : ∀ k : Fin d, nbr v k ≠ v) (H : ℝ) (ω : V → Bool) :
    isingFlipEnergyDiff (neighborCouplingMatrix nbr J) (fun _ ↦ H) ω v =
      bklClassEnergyDiff d J H (bklSiteClass nbr ω v) :=
  isingFlipEnergyDiff_eq_bklClassEnergyDiff_of_offDiag hJ hloop (fun _ _ ↦ rfl) H ω

/-! #### One-dimensional periodic chain ($d = 2$, $6$ BKL classes — Table S1) -/

/-- Periodic nearest-neighbor map on the 1D ring `Fin n` ($n \ge 1$): slot `0` is `(i + 1) mod n`
and slot `1` is `(i + n - 1) mod n`. -/
def bkl1DNeighbor (n : ℕ) [NeZero n] (i : Fin n) (k : Fin 2) : Fin n :=
  if k = 0 then ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  else ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
@[simp, grind =] theorem bkl1DNeighbor_zero (n : ℕ) [NeZero n] (i : Fin n) :
    bkl1DNeighbor n i 0 = ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := rfl
@[simp, grind =] theorem bkl1DNeighbor_one (n : ℕ) [NeZero n] (i : Fin n) :
    bkl1DNeighbor n i 1 = ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := rfl

private lemma bkl1DNeighbor_zero_eq_iff (n : ℕ) [NeZero n] (i j : Fin n) :
    bkl1DNeighbor n i 0 = j ↔ bkl1DNeighbor n j 1 = i := by
  simp only [bkl1DNeighbor_zero, bkl1DNeighbor_one, Fin.ext_iff]
  have hn : 0 < n := NeZero.pos n
  constructor <;> intro h
  · rw [← h]
    rcases lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + n - 1 = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [← h, Nat.mod_add_mod, show j.val + n - 1 + 1 = j.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- The 1D periodic chain coupling matrix `neighborCouplingMatrix (bkl1DNeighbor n) J` is symmetric
for every $n \ge 1$ and $J \in \mathbb{R}$. -/
theorem isSymm_neighborCouplingMatrix_bkl1DNeighbor (n : ℕ) [NeZero n] (J : ℝ) :
    (neighborCouplingMatrix (bkl1DNeighbor n) J).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [neighborCouplingMatrix_apply, Fin.sum_univ_two,
    bkl1DNeighbor_zero_eq_iff n i j, (bkl1DNeighbor_zero_eq_iff n j i).symm]; ring

private lemma mod_succ_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : (i.val + 1) % n ≠ i.val := by
  rcases lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [heq, Nat.mod_self]; omega

/-- For $n \ge 2$, neither periodic neighbor of $i \in \mathrm{Fin}\, n$ equals $i$. -/
theorem bkl1DNeighbor_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) (k : Fin 2) :
    bkl1DNeighbor n i k ≠ i := by
  fin_cases k <;> intro h
  · exact mod_succ_ne_self hn i (congrArg Fin.val h)
  · exact mod_succ_ne_self hn i (congrArg Fin.val ((bkl1DNeighbor_zero_eq_iff n i i).mpr h))

private lemma mod_succ_ne_mod_pred {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (i.val + 1) % n ≠ (i.val + n - 1) % n := by
  intro hv
  rcases eq_or_ne i.val 0 with hi0 | hi0
  · rw [hi0, zero_add, zero_add, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := i.val - 1) (by omega)] at hv
    rcases lt_or_eq_of_le (show i.val + 1 ≤ n from i.isLt) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [heq, Nat.mod_self] at hv; omega

/-- For $n \ge 3$, the two periodic neighbors of $i \in \mathrm{Fin}\, n$ are distinct vertices. -/
theorem bkl1DNeighbor_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    Function.Injective (bkl1DNeighbor n i) := by
  intro k₁ k₂ hk; fin_cases k₁ <;> fin_cases k₂ <;> first
    | rfl
    | exact absurd (congrArg Fin.val hk) (mod_succ_ne_mod_pred hn i)
    | exact absurd (congrArg Fin.val hk).symm (mod_succ_ne_mod_pred hn i)

/-- **Exact 1D periodic spin-flip energy formula**: for every $n \ge 2$, flipping spin $i \in
\mathrm{Fin}\, n$ changes the 1D periodic Ising Hamiltonian by
`bklClassEnergyDiff 2 J H (bklSiteClass (bkl1DNeighbor n) ω i)`. -/
theorem isingFlipEnergyDiff_bkl1D {n : ℕ} [NeZero n] (hn : 2 ≤ n) (J H : ℝ) (ω : Fin n → Bool)
    (i : Fin n) :
    isingFlipEnergyDiff (neighborCouplingMatrix (bkl1DNeighbor n) J) (fun _ ↦ H) ω i =
      bklClassEnergyDiff 2 J H (bklSiteClass (bkl1DNeighbor n) ω i) :=
  isingFlipEnergyDiff_neighborCouplingMatrix (isSymm_neighborCouplingMatrix_bkl1DNeighbor n J)
    (bkl1DNeighbor_ne_self hn i) H ω

/-- 1D BKL Class 1 (`0 : Fin 6`, $S_i = +1$, $2$ neighbors in $+1$): $\Delta E = 4 J + 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_two_0 (J H : ℝ) :
    bklClassEnergyDiff 2 J H 0 = 4 * J + 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 1D BKL Class 2 (`1 : Fin 6`, $S_i = +1$, $1$ neighbor in $+1$): $\Delta E = 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_two_1 (J H : ℝ) :
    bklClassEnergyDiff 2 J H 1 = 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]
/-- 1D BKL Class 3 (`2 : Fin 6`, $S_i = +1$, $0$ neighbors in $+1$): $\Delta E = -4 J + 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_two_2 (J H : ℝ) :
    bklClassEnergyDiff 2 J H 2 = -4 * J + 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 1D BKL Class 4 (`3 : Fin 6`, $S_i = -1$, $2$ neighbors in $+1$): $\Delta E = -4 J - 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_two_3 (J H : ℝ) :
    bklClassEnergyDiff 2 J H 3 = -4 * J - 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 1D BKL Class 5 (`4 : Fin 6`, $S_i = -1$, $1$ neighbor in $+1$): $\Delta E = -2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_two_4 (J H : ℝ) :
    bklClassEnergyDiff 2 J H 4 = -2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]
/-- 1D BKL Class 6 (`5 : Fin 6`, $S_i = -1$, $0$ neighbors in $+1$): $\Delta E = 4 J - 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_two_5 (J H : ℝ) :
    bklClassEnergyDiff 2 J H 5 = 4 * J - 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring

/-! #### Two-dimensional periodic square torus ($d = 4$, $10$ BKL classes — Table I) -/

/-- Periodic nearest-neighbor map on the 2D square torus `Fin n × Fin n` ($n \ge 1$): slots `0, 1`
step along `(i ± 1, j)` and slots `2, 3` step along `(i, j ± 1)`. -/
def bkl2DNeighbor (n : ℕ) [NeZero n] (p : Fin n × Fin n) (k : Fin 4) : Fin n × Fin n :=
  match k with
  | ⟨0, _⟩ => (bkl1DNeighbor n p.1 0, p.2)
  | ⟨1, _⟩ => (bkl1DNeighbor n p.1 1, p.2)
  | ⟨2, _⟩ => (p.1, bkl1DNeighbor n p.2 0)
  | ⟨3, _⟩ => (p.1, bkl1DNeighbor n p.2 1)
@[simp, grind =] theorem bkl2DNeighbor_zero (n : ℕ) [NeZero n] (p : Fin n × Fin n) :
    bkl2DNeighbor n p 0 = (bkl1DNeighbor n p.1 0, p.2) := rfl
@[simp, grind =] theorem bkl2DNeighbor_one (n : ℕ) [NeZero n] (p : Fin n × Fin n) :
    bkl2DNeighbor n p 1 = (bkl1DNeighbor n p.1 1, p.2) := rfl
@[simp, grind =] theorem bkl2DNeighbor_two (n : ℕ) [NeZero n] (p : Fin n × Fin n) :
    bkl2DNeighbor n p 2 = (p.1, bkl1DNeighbor n p.2 0) := rfl
@[simp, grind =] theorem bkl2DNeighbor_three (n : ℕ) [NeZero n] (p : Fin n × Fin n) :
    bkl2DNeighbor n p 3 = (p.1, bkl1DNeighbor n p.2 1) := rfl

/-- The 2D periodic square-torus coupling matrix `neighborCouplingMatrix (bkl2DNeighbor n) J` is
symmetric for every $n \ge 1$ and $J \in \mathbb{R}$. -/
theorem isSymm_neighborCouplingMatrix_bkl2DNeighbor (n : ℕ) [NeZero n] (J : ℝ) :
    (neighborCouplingMatrix (bkl2DNeighbor n) J).IsSymm := by
  refine Matrix.IsSymm.ext fun a b ↦ ?_
  simp only [neighborCouplingMatrix_apply, Fin.sum_univ_four, bkl2DNeighbor, Prod.ext_iff,
    bkl1DNeighbor_zero_eq_iff n a.1 b.1, (bkl1DNeighbor_zero_eq_iff n b.1 a.1).symm,
    bkl1DNeighbor_zero_eq_iff n a.2 b.2, (bkl1DNeighbor_zero_eq_iff n b.2 a.2).symm,
    eq_comm (a := a.1), eq_comm (a := a.2)]
  ring

/-- For $n \ge 2$, none of the four periodic neighbors of $p \in \mathrm{Fin}\, n \times
\mathrm{Fin}\, n$ equals $p$. -/
theorem bkl2DNeighbor_ne_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p : Fin n × Fin n) (k : Fin 4) :
    bkl2DNeighbor n p k ≠ p := by
  fin_cases k <;> intro h <;> simp only [bkl2DNeighbor, Prod.ext_iff] at h
  · exact bkl1DNeighbor_ne_self hn p.1 0 h.1
  · exact bkl1DNeighbor_ne_self hn p.1 1 h.1
  · exact bkl1DNeighbor_ne_self hn p.2 0 h.2
  · exact bkl1DNeighbor_ne_self hn p.2 1 h.2

/-- For $n \ge 3$, the four periodic neighbors of $p \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n$
are pairwise distinct vertices. -/
theorem bkl2DNeighbor_injective {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : Fin n × Fin n) :
    Function.Injective (bkl2DNeighbor n p) := by
  have h2 : 2 ≤ n := by omega
  have hinj1 := bkl1DNeighbor_injective hn p.1
  have hinj2 := bkl1DNeighbor_injective hn p.2
  intro k₁ k₂ hk
  fin_cases k₁ <;> fin_cases k₂ <;> simp only [bkl2DNeighbor, Prod.ext_iff] at hk <;> first
    | rfl
    | exact absurd (@hinj1 0 1 hk.1) (by decide)
    | exact absurd (@hinj1 1 0 hk.1) (by decide)
    | exact absurd (@hinj2 0 1 hk.2) (by decide)
    | exact absurd (@hinj2 1 0 hk.2) (by decide)
    | exact absurd hk.1 (bkl1DNeighbor_ne_self h2 p.1 _)
    | exact absurd hk.1.symm (bkl1DNeighbor_ne_self h2 p.1 _)

/-- **Exact 2D periodic square-torus spin-flip energy formula**: for every $n \ge 2$, flipping spin
$p \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n$ changes the 2D periodic Ising Hamiltonian by
`bklClassEnergyDiff 4 J H (bklSiteClass (bkl2DNeighbor n) ω p)`. -/
theorem isingFlipEnergyDiff_bkl2D {n : ℕ} [NeZero n] (hn : 2 ≤ n) (J H : ℝ)
    (ω : Fin n × Fin n → Bool) (p : Fin n × Fin n) :
    isingFlipEnergyDiff (neighborCouplingMatrix (bkl2DNeighbor n) J) (fun _ ↦ H) ω p =
      bklClassEnergyDiff 4 J H (bklSiteClass (bkl2DNeighbor n) ω p) :=
  isingFlipEnergyDiff_neighborCouplingMatrix (isSymm_neighborCouplingMatrix_bkl2DNeighbor n J)
    (bkl2DNeighbor_ne_self hn p) H ω

/-- 2D BKL Class 1 (`0 : Fin 10`, $S_i = +1$, $4$ neighbors in $+1$): $\Delta E = 8 J + 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_0 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 0 = 8 * J + 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 2D BKL Class 2 (`1 : Fin 10`, $S_i = +1$, $3$ neighbors in $+1$): $\Delta E = 4 J + 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_1 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 1 = 4 * J + 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 2D BKL Class 3 (`2 : Fin 10`, $S_i = +1$, $2$ neighbors in $+1$): $\Delta E = 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_2 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 2 = 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]
/-- 2D BKL Class 4 (`3 : Fin 10`, $S_i = +1$, $1$ neighbor in $+1$): $\Delta E = -4 J + 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_3 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 3 = -4 * J + 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 2D BKL Class 5 (`4 : Fin 10`, $S_i = +1$, $0$ neighbors in $+1$): $\Delta E = -8 J + 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_4 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 4 = -8 * J + 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 2D BKL Class 6 (`5 : Fin 10`, $S_i = -1$, $4$ neighbors in $+1$): $\Delta E = -8 J - 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_5 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 5 = -8 * J - 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 2D BKL Class 7 (`6 : Fin 10`, $S_i = -1$, $3$ neighbors in $+1$): $\Delta E = -4 J - 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_6 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 6 = -4 * J - 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 2D BKL Class 8 (`7 : Fin 10`, $S_i = -1$, $2$ neighbors in $+1$): $\Delta E = -2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_7 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 7 = -2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]
/-- 2D BKL Class 9 (`8 : Fin 10`, $S_i = -1$, $1$ neighbor in $+1$): $\Delta E = 4 J - 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_8 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 8 = 4 * J - 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring
/-- 2D BKL Class 10 (`9 : Fin 10`, $S_i = -1$, $0$ neighbors in $+1$): $\Delta E = 8 J - 2 H$. -/
@[simp, grind =] theorem bklClassEnergyDiff_four_9 (J H : ℝ) :
    bklClassEnergyDiff 4 J H 9 = 8 * J - 2 * H := by
  rw [bklClassEnergyDiff_def]; norm_num [bklClassEquiv_symm_apply]; ring

/-- **Boundary sharpness at $n = 1$**: on `Fin 1 × Fin 1`, all four periodic bonds are self-loops
whose spin products $s_p^2 = 1$ are invariant under flipping $p$, so $\Delta E = 2 s(\omega_p) H$.
-/
theorem isingFlipEnergyDiff_bkl2D_fin_one (J H : ℝ) (ω : Fin 1 × Fin 1 → Bool)
    (p : Fin 1 × Fin 1) :
    isingFlipEnergyDiff (neighborCouplingMatrix (bkl2DNeighbor 1) J) (fun _ ↦ H) ω p =
      2 * isingSpin (ω p) * H := by
  rw [isingFlipEnergyDiff_const_field_of_isSymm (isSymm_neighborCouplingMatrix_bkl2DNeighbor 1 J)]
  have hempty : (Finset.univ : Finset (Fin 1 × Fin 1)).erase p = ∅ := by
    ext q; simp [Subsingleton.elim q p]
  rw [hempty, Finset.sum_empty, zero_add]

end BKLSpinClasses

end Papers.arxiv_2607_16735
