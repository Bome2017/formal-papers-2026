module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen,
   "Towards the characterization of minimum weight codewords of Schubert codes",
   arXiv:2603.14247 (v2), https://arxiv.org/abs/2603.14247v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14247.MissingCells
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lemma `\label{lb}` (c), Threshold `q₀(ℓ)`, and Theorem `\label{ineq:prel}`

Formalizes Lemma `\label{lb}` (c) (`lemma_lb_part_c`) together with its strengthening
(`lemma_lb_part_b_sharp`) and boundary lower bound (`lemma_lb_part_b_exceptional`), the threshold
function `q₀(ℓ)` (`thresholdQ₀`, `thresholdQ₀_def`, `thresholdQ₀_two`, `thresholdQ₀_strictMono`,
`tendsto_thresholdQ₀_div_atTop` from L583, L1030, and L1104–1108), and Theorem `\label{ineq:prel}`
(`thm_ineq_prel_real`, `thm_ineq_prel`) from Datta, Dutta, and Johnsen, *Towards the
characterization of minimum weight codewords of Schubert codes*, `arXiv:2603.14247v2`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_14247

open scoped Finset Grassmannian

private lemma strictMono_fin_of_succ {ℓ m : ℕ} (f : Fin ℓ → Fin m)
    (h : ∀ j : ℕ, ∀ hj : j + 1 < ℓ,
      (f ⟨j, Nat.lt_of_succ_lt hj⟩ : ℕ) < (f ⟨j + 1, hj⟩ : ℕ)) : StrictMono f := by
  cases ℓ with
  | zero => intro i; exact i.elim0
  | succ _ =>
    exact Fin.strictMono_iff_lt_succ.2 fun i ↦ Fin.lt_def.mpr (h i.1 (Nat.succ_lt_succ i.isLt))

private lemma schubertDim_add_of_eq_except_one {ℓ m₁ m₂ : ℕ}
    (γ₁ : Fin ℓ ↪o Fin m₁) (γ₂ : Fin ℓ ↪o Fin m₂) (p : Fin ℓ) (d : ℕ)
    (hother : ∀ i : Fin ℓ, i ≠ p → (γ₁ i : ℕ) = (γ₂ i : ℕ))
    (hp : (γ₁ p : ℕ) + d = (γ₂ p : ℕ)) :
    Grassmannian.schubertDim γ₁ + d = Grassmannian.schubertDim γ₂ := by
  rw [Grassmannian.schubertDim_def, Grassmannian.schubertDim_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have hsum : ∑ i ∈ Finset.univ.erase p, ((γ₁ i : ℕ) - (i : ℕ)) =
      ∑ i ∈ Finset.univ.erase p, ((γ₂ i : ℕ) - (i : ℕ)) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hother i (Finset.mem_erase.mp hi).1]
  have hp1 := Grassmannian.val_le_orderEmbedding_apply γ₁ p; rw [hsum]; omega

private def decAtEmb {ℓ m : ℕ} (γ : Fin ℓ ↪o Fin m) (p : Fin ℓ)
    (hprev : ∀ hp : 0 < (p : ℕ), (γ ⟨p.1 - 1, by omega⟩ : ℕ) + 1 < (γ p : ℕ)) :
    Fin ℓ ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin ℓ ↦ ⟨if (i : ℕ) = (p : ℕ) then (γ p : ℕ) - 1 else (γ i : ℕ), by
      split_ifs <;> [exact lt_of_le_of_lt (Nat.sub_le _ _) (γ p).isLt; exact (γ i).isLt]⟩)
    (strictMono_fin_of_succ _ fun j hj ↦ by
      have hγ := Fin.lt_def.mp (γ.strictMono
        (Fin.lt_def.mpr (Nat.lt_succ_self j) : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin ℓ) < ⟨j + 1, hj⟩))
      dsimp only; split_ifs with h1 h2 h2
      · omega
      · have hpj : p = ⟨j, Nat.lt_of_succ_lt hj⟩ := Fin.ext h1.symm
        subst hpj; exact lt_of_le_of_lt (Nat.sub_le _ _) hγ
      · have hp := hprev (by omega : 0 < (p : ℕ))
        have hp1 : p = ⟨j + 1, hj⟩ := Fin.ext h2.symm
        subst hp1
        have hlt : (γ ⟨j, Nat.lt_of_succ_lt hj⟩ : ℕ) + 1 < (γ ⟨j + 1, hj⟩ : ℕ) := hp
        omega
      · exact hγ)

private lemma decAtEmb_le {ℓ m : ℕ} (γ : Fin ℓ ↪o Fin m) (p : Fin ℓ)
    (hprev : ∀ hp : 0 < (p : ℕ), (γ ⟨p.1 - 1, by omega⟩ : ℕ) + 1 < (γ p : ℕ)) :
    decAtEmb γ p hprev ≤ γ := fun i ↦ Fin.le_iff_val_le_val.mpr <| by
  change (if (i : ℕ) = (p : ℕ) then (γ p : ℕ) - 1 else (γ i : ℕ)) ≤ (γ i : ℕ)
  split_ifs with h <;> [rw [Fin.ext h]; rfl]; exact Nat.sub_le _ _

private lemma schubertDim_decAtEmb_add {ℓ m : ℕ} (γ : Fin ℓ ↪o Fin m) (p : Fin ℓ)
    (hpos : 0 < (γ p : ℕ))
    (hprev : ∀ hp : 0 < (p : ℕ), (γ ⟨p.1 - 1, by omega⟩ : ℕ) + 1 < (γ p : ℕ)) :
    Grassmannian.schubertDim (decAtEmb γ p hprev) + 1 = Grassmannian.schubertDim γ :=
  schubertDim_add_of_eq_except_one _ γ p 1
    (fun i hi ↦ by
      change (if (i : ℕ) = (p : ℕ) then _ else _) = _
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h) hi)])
    (by change (if (p : ℕ) = (p : ℕ) then (γ p : ℕ) - 1 else _) + 1 = (γ p : ℕ)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; omega)

/-! ### 1. Lemma `\label{lb}` (c), Strengthening, and Boundary Lower Bound -/

section RepairedLemmaLB

private lemma sum_missing_ge_two_cells {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) {γ : Fin ℓ ↪o Fin m}
    (hmem : γ ∈ missingCellIndices α hnc) (hne : γ ≠ tildeAlpha α hnc) {d : ℕ}
    (hd : d ≤ Grassmannian.schubertDim γ +
      ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
        (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1)) :
    Fintype.card K ^ Grassmannian.schubertDim α + Fintype.card K ^ d ≤
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
            Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc))) := by
  rw [card_schubertSubvariety_sub_eq_sum_missing, Finset.mul_sum]
  have hsub : {tildeAlpha α hnc, γ} ⊆ missingCellIndices α hnc := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> [exact tildeAlpha_mem_missingCellIndices α hnc; exact hmem]
  have hsum := Finset.sum_le_sum_of_subset
    (f := fun δ ↦ Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
      (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
      Fintype.card K ^ Grassmannian.schubertDim δ) hsub
  rw [Finset.sum_pair hne.symm, ← pow_add, ← pow_add, add_comm (_ - _ - 1),
    schubertDim_tildeAlpha_add α hnc] at hsum
  have hpow : Fintype.card K ^ d ≤
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
        (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1 +
        Grassmannian.schubertDim γ) :=
    Nat.pow_le_pow_right Fintype.card_pos (by omega)
  exact le_trans (Nat.add_le_add le_rfl hpow) hsum

private lemma missing_of_decAtEmb {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α) (p : Fin ℓ) (hp0 : (p : ℕ) ≠ lastGapIndex α)
    (hp1 : (p : ℕ) ≠ lastGapIndex α + 1) (hpos : 0 < (tildeAlpha α hnc p : ℕ))
    (hprev : ∀ hp : 0 < (p : ℕ),
      (tildeAlpha α hnc ⟨p.1 - 1, by omega⟩ : ℕ) + 1 < (tildeAlpha α hnc p : ℕ)) :
    Fintype.card K ^ Grassmannian.schubertDim α +
        Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc) ≤
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
            Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc))) := by
  have hk₁ := lastGapIndex_add_one_lt hnc; have hk₀ := Nat.lt_of_succ_lt hk₁
  have hmem : decAtEmb (tildeAlpha α hnc) p hprev ∈ missingCellIndices α hnc :=
    (mem_missingCellIndices_iff hnc).mpr
      ⟨Finset.mem_Iic.mpr (le_trans (decAtEmb_le _ p hprev)
        (Finset.mem_Iic.mp ((mem_missingCellIndices_iff hnc).mp
          (tildeAlpha_mem_missingCellIndices α hnc)).1)),
      by change (if (⟨lastGapIndex α + 1, hk₁⟩ : Fin ℓ).1 = (p : ℕ) then _ else _) =
          (if (⟨lastGapIndex α, hk₀⟩ : Fin ℓ).1 = (p : ℕ) then _ else _) + 1
         rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hp1),
           ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hp0)]
         exact ((mem_missingCellIndices_iff hnc).mp (tildeAlpha_mem_missingCellIndices α hnc)).2⟩
  have hne : decAtEmb (tildeAlpha α hnc) p hprev ≠ tildeAlpha α hnc := fun hEq ↦ by
    have h0 := congr_arg (fun f : Fin ℓ ↪o Fin m ↦ (f p : ℕ)) hEq
    change (if (p : ℕ) = (p : ℕ) then (tildeAlpha α hnc p : ℕ) - 1 else _) = _ at h0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at h0; omega
  have hdim := schubertDim_decAtEmb_add (tildeAlpha α hnc) p hpos hprev
  have htilde := schubertDim_tildeAlpha_add α hnc
  have hα' := schubertDim_schubertStepPred_add α hnc
  have hgap := gap_at_lastGapIndex hnc
  exact sum_missing_ge_two_cells b α hnc hmem hne (by omega)

/-- Strengthening of Lemma `\label{lb}` (c) outside `(0, ..., ℓ - 3, a, m - 1)`:
holds whenever `k₀ < ℓ - 2` or some `j < ℓ - 2` satisfies `α_j ≠ j`. -/
theorem lemma_lb_part_b_sharp {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hcond : lastGapIndex α < ℓ - 2 ∨ ∃ j : Fin (ℓ - 2),
      (α ⟨j.1, by have := two_le_of_not_isConsecutive hnc; omega⟩ : ℕ) ≠ j.1) :
    Fintype.card K ^ Grassmannian.schubertDim α +
        Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc) ≤
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
            Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc))) := by
  have hℓ := two_le_of_not_isConsecutive hnc; have hk₁ := lastGapIndex_add_one_lt hnc
  have hgap := gap_at_lastGapIndex hnc
  by_cases hk₂ : lastGapIndex α + 2 < ℓ
  · have hlt1 := Fin.lt_def.mp (α.strictMono
      (Fin.lt_def.mpr (Nat.lt_succ_self _) :
        (⟨lastGapIndex α + 1, hk₁⟩ : Fin ℓ) < ⟨lastGapIndex α + 2, hk₂⟩))
    have hpos : 0 < (tildeAlpha α hnc ⟨lastGapIndex α + 2, hk₂⟩ : ℕ) := by
      rw [tildeAlpha_apply_ne hnc (by simp)]; omega
    refine missing_of_decAtEmb b α hnc ⟨lastGapIndex α + 2, hk₂⟩ (by simp) (by simp) hpos
      fun _ ↦ ?_
    rw [show (⟨(⟨lastGapIndex α + 2, hk₂⟩ : Fin ℓ).1 - 1, by omega⟩ : Fin ℓ) =
        ⟨lastGapIndex α + 1, hk₁⟩ from Fin.ext (by simp),
      tildeAlpha_apply_succ hnc, tildeAlpha_apply_ne hnc (by simp)]; omega
  · have hk₀_eq : lastGapIndex α = ℓ - 2 := by omega
    have hex : ∃ j : ℕ, ∃ _ : j < ℓ - 2, (α ⟨j, by omega⟩ : ℕ) ≠ j := by
      rcases hcond with hlt | ⟨j, hj⟩
      · exact absurd hk₀_eq hlt.ne
      · exact ⟨j.1, j.isLt, hj⟩
    classical
    let k' := Nat.find hex; have hk'_spec := Nat.find_spec hex
    have hk'_lt : k' < ℓ - 2 := hk'_spec.1
    have hk'_gt : k' < (α ⟨k', by omega⟩ : ℕ) := by
      have h1 := Grassmannian.val_le_orderEmbedding_apply α ⟨k', by omega⟩
      have h2 := hk'_spec.2
      dsimp only [k'] at h1 ⊢
      change k' ≤ (α ⟨k', by omega⟩ : ℕ) at h1
      dsimp only [k'] at h1
      omega
    have hk'_min : ∀ (j : ℕ) (hj : j < k'),
        (α ⟨j, lt_trans hj (lt_trans hk'_lt (by omega))⟩ : ℕ) = j := fun j hj ↦ by
      by_contra hne; exact Nat.find_min hex hj ⟨lt_trans hj hk'_lt, hne⟩
    have hpos : 0 < (tildeAlpha α hnc ⟨k', by omega⟩ : ℕ) := by
      rw [tildeAlpha_apply_ne hnc (by simp; omega)]; omega
    refine missing_of_decAtEmb b α hnc ⟨k', by omega⟩ (by simp; omega) (by simp; omega) hpos
      fun hp ↦ ?_
    rw [tildeAlpha_apply_ne hnc (by change k' - 1 ≠ lastGapIndex α + 1; omega),
      tildeAlpha_apply_ne hnc (by change k' ≠ lastGapIndex α + 1; omega),
      hk'_min (k' - 1) (by change 0 < k' at hp; omega)]
    change (k' - 1) + 1 < (α ⟨k', by omega⟩ : ℕ); change 0 < k' at hp; omega

/-- Lemma `\label{lb}` (c) (`Final_version__accepted_.tex` L549): when `k < ℓ - 1`
(`lastGapIndex α < ℓ - 2` in `0`-based indexing),
`q^{δ(α)} + q^{δ(α')} ≤ q^{α_{k+1} - α_k - 1}(|Ω_α| - q^{ℓ - k}|Ω_{α'}|)`. -/
theorem lemma_lb_part_c {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hk : lastGapIndex α < ℓ - 2) :
    Fintype.card K ^ Grassmannian.schubertDim α +
        Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc) ≤
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
            Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc))) :=
  lemma_lb_part_b_sharp b α hnc (Or.inl hk)

/-- Companion lower bound on the `k₀ = ℓ - 2` family `α = (0, ..., ℓ - 3, a, α_{ℓ-1})`
with `ℓ - 1 ≤ a`: `q^{δ(α)} + q^{δ(α') - 1} ≤ q^{gap} (|Ω_α| - q^{ℓ - k} |Ω_{α'}|)`. -/
theorem lemma_lb_part_b_exceptional {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α) (hk₀ : lastGapIndex α = ℓ - 2)
    (hinit : ∀ j : Fin (ℓ - 2),
      (α ⟨j.1, by have := two_le_of_not_isConsecutive hnc; omega⟩ : ℕ) = j.1)
    (ha : ℓ - 1 ≤ (α ⟨ℓ - 2, by have := two_le_of_not_isConsecutive hnc; omega⟩ : ℕ)) :
    Fintype.card K ^ Grassmannian.schubertDim α +
        Fintype.card K ^ (Grassmannian.schubertDim (schubertStepPred α hnc) - 1) ≤
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
            Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc))) := by
  have hℓ := two_le_of_not_isConsecutive hnc; have hk₁ := lastGapIndex_add_one_lt hnc
  have hk₀_lt := Nat.lt_of_succ_lt hk₁
  have hτ0 : (tildeAlpha α hnc ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) =
      (α ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) := tildeAlpha_apply_ne hnc (by simp)
  have ha_ge : ℓ - 1 ≤ (α ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) := by
    rwa [show (⟨lastGapIndex α, hk₀_lt⟩ : Fin ℓ) = ⟨ℓ - 2, by omega⟩ from Fin.ext hk₀]
  have hpos0 : 0 < (tildeAlpha α hnc ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) := by rw [hτ0]; omega
  have hprev0 : ∀ hp : 0 < (⟨lastGapIndex α, hk₀_lt⟩ : Fin ℓ).1,
      (tildeAlpha α hnc ⟨(⟨lastGapIndex α, hk₀_lt⟩ : Fin ℓ).1 - 1, by omega⟩ : ℕ) + 1 <
        (tildeAlpha α hnc ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) := fun hp ↦ by
    change 0 < lastGapIndex α at hp
    rw [tildeAlpha_apply_ne hnc (by change lastGapIndex α - 1 ≠ lastGapIndex α + 1; omega),
      hinit ⟨lastGapIndex α - 1, by omega⟩, hτ0]
    change (lastGapIndex α - 1) + 1 < (α ⟨lastGapIndex α, hk₀_lt⟩ : ℕ); omega
  let τ₁ := decAtEmb (tildeAlpha α hnc) ⟨lastGapIndex α, hk₀_lt⟩ hprev0
  have hτ₁_0 : (τ₁ ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) = (α ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) - 1 := by
    change (if lastGapIndex α = lastGapIndex α then _ else _) = _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hτ0]
  have hτ₁_1 : (τ₁ ⟨lastGapIndex α + 1, hk₁⟩ : ℕ) = (α ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) + 1 := by
    change (if lastGapIndex α + 1 = lastGapIndex α then _ else _) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), tildeAlpha_apply_succ hnc]
  have hprev1 : ∀ hp : 0 < (⟨lastGapIndex α + 1, hk₁⟩ : Fin ℓ).1,
      (τ₁ ⟨(⟨lastGapIndex α + 1, hk₁⟩ : Fin ℓ).1 - 1, by omega⟩ : ℕ) + 1 <
        (τ₁ ⟨lastGapIndex α + 1, hk₁⟩ : ℕ) := fun _ ↦ by
    rw [show (⟨(⟨lastGapIndex α + 1, hk₁⟩ : Fin ℓ).1 - 1, by omega⟩ : Fin ℓ) =
        ⟨lastGapIndex α, hk₀_lt⟩ from Fin.ext (by simp), hτ₁_0, hτ₁_1]; omega
  have hpos1 : 0 < (τ₁ ⟨lastGapIndex α + 1, hk₁⟩ : ℕ) := by rw [hτ₁_1]; omega
  let exeAlpha := decAtEmb τ₁ ⟨lastGapIndex α + 1, hk₁⟩ hprev1
  have hexe0 : (exeAlpha ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) =
      (α ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) - 1 := by
    change (if lastGapIndex α = lastGapIndex α + 1 then _ else _) = _
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hτ₁_0]
  have hexe1 : (exeAlpha ⟨lastGapIndex α + 1, hk₁⟩ : ℕ) =
      (α ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) := by
    change (if lastGapIndex α + 1 = lastGapIndex α + 1 then _ else _) = _
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hτ₁_1]; omega
  have hmem : exeAlpha ∈ missingCellIndices α hnc := (mem_missingCellIndices_iff hnc).mpr
    ⟨Finset.mem_Iic.mpr (le_trans (decAtEmb_le τ₁ _ hprev1) (le_trans (decAtEmb_le _ _ hprev0)
      (Finset.mem_Iic.mp ((mem_missingCellIndices_iff hnc).mp
        (tildeAlpha_mem_missingCellIndices α hnc)).1))),
    by rw [hexe0, hexe1]; omega⟩
  have hne : exeAlpha ≠ tildeAlpha α hnc := fun hEq ↦ by
    have h0 := congr_arg (fun f : Fin ℓ ↪o Fin m ↦ (f ⟨lastGapIndex α + 1, hk₁⟩ : ℕ)) hEq
    rw [hexe1, tildeAlpha_apply_succ hnc] at h0; omega
  have hd1 := schubertDim_decAtEmb_add (tildeAlpha α hnc) ⟨lastGapIndex α, hk₀_lt⟩ hpos0 hprev0
  have hd2 := schubertDim_decAtEmb_add τ₁ ⟨lastGapIndex α + 1, hk₁⟩ hpos1 hprev1
  have htilde := schubertDim_tildeAlpha_add α hnc
  have hα' := schubertDim_schubertStepPred_add α hnc
  have hgap : (α ⟨lastGapIndex α, hk₀_lt⟩ : ℕ) + 2 ≤ (α ⟨lastGapIndex α + 1, hk₁⟩ : ℕ) :=
    gap_at_lastGapIndex hnc
  have hsub : ℓ - (lastGapIndex α + 1) = 1 := by rw [hk₀]; omega
  rw [hsub] at hα'
  have hd_eq : Grassmannian.schubertDim (schubertStepPred α hnc) =
      Grassmannian.schubertDim exeAlpha +
        ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) + 1 := by
    have h1 : Grassmannian.schubertDim (tildeAlpha α hnc) =
        Grassmannian.schubertDim exeAlpha + 2 := by rw [← hd1, ← hd2]
    have h2 : Grassmannian.schubertDim (schubertStepPred α hnc) + 1 =
        Grassmannian.schubertDim (tildeAlpha α hnc) +
          ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
            (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) := by
      rw [hα', ← htilde]
    rw [h1] at h2; omega
  exact sum_missing_ge_two_cells b α hnc hmem hne (by rw [hd_eq]; omega)

end RepairedLemmaLB

/-! ### 2. Threshold `q₀(ℓ)`, Asymptotics, and Theorem `\label{ineq:prel}` -/

section ThresholdAndPrelimIneq

/-- The field-size threshold `q₀(ℓ) = 2^{1/(ℓ - 1)} / (2^{1/(ℓ - 1)} - 1)` for `ℓ ≥ 2`. -/
noncomputable def thresholdQ₀ (ℓ : ℕ) : ℝ :=
  (2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1)) / ((2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1)) - 1)

/-- Definitional unfolding of `thresholdQ₀`. -/
theorem thresholdQ₀_def (ℓ : ℕ) :
    thresholdQ₀ ℓ =
      (2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1)) / ((2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1)) - 1) := by rfl

/-- Exact value `q₀(2) = 2`. -/
@[simp]
theorem thresholdQ₀_two : thresholdQ₀ 2 = 2 := by rw [thresholdQ₀_def]; norm_num

private lemma one_lt_rpow_inv_sub_one {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    1 < (2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1)) := by
  have h1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (one_div_pos.mpr (sub_pos.mpr h1))

/-- Identity `q₀(ℓ) = 1 + 1 / (2^{1/(ℓ - 1)} - 1)` for `ℓ ≥ 2`. -/
theorem thresholdQ₀_eq_one_add {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    thresholdQ₀ ℓ = 1 + 1 / ((2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1)) - 1) := by
  have hne : (2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1)) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_rpow_inv_sub_one hℓ)).ne'
  rw [thresholdQ₀_def]; field_simp [hne]; ring

/-- Remark (L634, L1030 & L1105): `q₀(ℓ)` is strictly increasing for `ℓ ≥ 2`. -/
theorem thresholdQ₀_strictMono {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : 2 ≤ ℓ₁) (h : ℓ₁ < ℓ₂) :
    thresholdQ₀ ℓ₁ < thresholdQ₀ ℓ₂ := by
  have h1 : (0 : ℝ) < (ℓ₁ : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < ℓ₁))
  have hc := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (one_div_lt_one_div_of_lt h1 (sub_lt_sub_right (Nat.cast_lt.mpr h) 1))
  have hc₂ : 0 < (2 : ℝ) ^ ((1 : ℝ) / ((ℓ₂ : ℝ) - 1)) - 1 :=
    sub_pos.mpr (one_lt_rpow_inv_sub_one (le_trans hℓ₁ h.le))
  rw [thresholdQ₀_eq_one_add hℓ₁, thresholdQ₀_eq_one_add (le_trans hℓ₁ h.le)]
  exact add_lt_add_right (one_div_lt_one_div_of_lt hc₂ (sub_lt_sub_right hc 1)) 1

/-- Lower bound `2 ≤ thresholdQ₀ ℓ` for all `2 ≤ ℓ`. -/
theorem thresholdQ₀_ge_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 2 ≤ thresholdQ₀ ℓ := by
  rcases hℓ.eq_or_lt with rfl | hlt
  · rw [thresholdQ₀_two]
  · rw [← thresholdQ₀_two]; exact (thresholdQ₀_strictMono (le_refl 2) hlt).le

/-- Equivalence `(q / (q - 1))^{ℓ - 1} < 2` when `thresholdQ₀ ℓ < q` and `2 ≤ ℓ`. -/
theorem pow_div_sub_one_lt_two_of_gt_thresholdQ₀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {q : ℝ}
    (hq : thresholdQ₀ ℓ < q) : (q / (q - 1)) ^ (ℓ - 1) < 2 := by
  have hq2 := (thresholdQ₀_ge_two hℓ).trans_lt hq; have hqm : 0 < q - 1 := by linarith
  let c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1))
  have hcm : 0 < c - 1 := sub_pos.mpr (one_lt_rpow_inv_sub_one hℓ)
  have hmul1 : c < q * (c - 1) := (div_lt_iff₀ hcm).mp (by rwa [thresholdQ₀_def] at hq)
  have hdiv : q / (q - 1) < c := (div_lt_iff₀ hqm).mpr (by linarith)
  refine (pow_lt_pow_left₀ hdiv (div_nonneg (by linarith) hqm.le)
    (by omega : ℓ - 1 ≠ 0)).trans_eq ?_
  rw [← Real.rpow_natCast c (ℓ - 1)]
  change ((2 : ℝ) ^ ((1 : ℝ) / ((ℓ : ℝ) - 1))) ^ ((ℓ - 1 : ℕ) : ℝ) = 2
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have h1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  rw [one_div_mul_cancel (sub_ne_zero.mpr h1.ne'), Real.rpow_one]

/-- Remark (L1106): `lim_{ℓ → ∞} q₀(ℓ) / ℓ = 1 / ln 2`. -/
theorem tendsto_thresholdQ₀_div_atTop :
    Filter.Tendsto (fun ℓ : ℕ ↦ thresholdQ₀ ℓ / (ℓ : ℝ)) Filter.atTop
      (nhds (1 / Real.log 2)) := by
  let u : ℕ → ℝ := fun ℓ ↦ 1 / ((ℓ : ℝ) - 1)
  have hu_atTop : Filter.Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
  have hu0 : Filter.Tendsto u Filter.atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp hu_atTop).congr fun _ ↦ (one_div _).symm
  have hu_ne : Filter.Tendsto u Filter.atTop (nhdsWithin 0 ({(0 : ℝ)}ᶜ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0 ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
    have h1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
    exact (one_div_pos.mpr (sub_pos.mpr h1)).ne'
  have hderiv : Filter.Tendsto (fun h : ℝ ↦ ((2 : ℝ) ^ h - 1) / h)
      (nhdsWithin 0 ({(0 : ℝ)}ᶜ)) (nhds (Real.log 2)) := by
    simpa [smul_eq_mul, inv_mul_eq_div] using (Real.hasStrictDerivAt_const_rpow
      (by norm_num : (0 : ℝ) < 2) 0).hasDerivAt.tendsto_slope_zero
  have hf3 : Filter.Tendsto (fun ℓ : ℕ ↦ u ℓ / ((2 : ℝ) ^ u ℓ - 1)) Filter.atTop
      (nhds (1 / Real.log 2)) := by
    simpa [Function.comp_def, one_div, inv_div] using
      (hderiv.inv₀ (Real.log_pos (by norm_num)).ne').comp hu_ne
  have hf1 : Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) ^ u ℓ) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using ((Real.hasStrictDerivAt_const_rpow
      (by norm_num : (0 : ℝ) < 2) 0).hasDerivAt.continuousAt.tendsto).comp hu0
  have hf2 : Filter.Tendsto (fun ℓ : ℕ ↦ ((ℓ : ℝ) - 1) / (ℓ : ℝ)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) / (ℓ : ℝ)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine (by simpa using tendsto_const_nhds.sub h0 :
      Filter.Tendsto (fun ℓ : ℕ ↦ (1 : ℝ) - 1 / (ℓ : ℝ)) Filter.atTop (nhds 1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with ℓ hℓ
    have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hℓ0]
  have hprod := (hf1.mul hf2).mul hf3; rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with ℓ hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  have hℓ1 : (ℓ : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr h1.ne'
  have hcm : (2 : ℝ) ^ u ℓ - 1 ≠ 0 := (sub_pos.mpr (one_lt_rpow_inv_sub_one hℓ)).ne'
  rw [thresholdQ₀_def]
  change (2 : ℝ) ^ u ℓ * (((ℓ : ℝ) - 1) / (ℓ : ℝ)) * (u ℓ / ((2 : ℝ) ^ u ℓ - 1)) =
    ((2 : ℝ) ^ u ℓ / ((2 : ℝ) ^ u ℓ - 1)) / (ℓ : ℝ)
  dsimp only [u]; field_simp [hℓ0, hℓ1, hcm]

/-- Non-truncation helper for `thm_ineq_prel`: `q^{δ(α)} ≤ q^{m - ℓ} |Ω_{\widecheck{α}}|`
under `α_{ℓ - 1} = m - 1`. -/
theorem pow_schubertDim_le_pow_mul_natCard_trunc {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓ : 1 ≤ ℓ)
    (α : Fin ℓ ↪o Fin m) (hlast : (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) = m - 1) :
    Fintype.card K ^ Grassmannian.schubertDim α ≤
      Fintype.card K ^ (m - ℓ) *
        Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) := by
  rw [Grassmannian.natCard_schubertSubvariety]
  have hle := Finset.single_le_sum (f := fun β ↦ Fintype.card K ^ Grassmannian.schubertDim β)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iic.mpr (le_refl (schubertTrunc α)))
  have hmul := Nat.mul_le_mul_left (Fintype.card K ^ (m - ℓ)) hle
  rw [← pow_add, add_comm, schubertDim_schubertTrunc_add_of_last_eq hℓ α hlast] at hmul; exact hmul

private lemma natCard_trunc_exceptional_lt {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓ : 2 ≤ ℓ)
    (α : Fin ℓ ↪o Fin m) (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    (hinit : ∀ j : Fin (ℓ - 2), (α ⟨j.1, by omega⟩ : ℕ) = j.1) :
    (Fintype.card K : ℝ) ^ (m - ℓ) *
        (Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) : ℝ) <
      (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α *
        ((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1)) := by
  let q := Fintype.card K; have hq1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have ha_ge : ℓ - 2 ≤ (α ⟨ℓ - 2, by omega⟩ : ℕ) :=
    Grassmannian.val_le_orderEmbedding_apply α ⟨ℓ - 2, by omega⟩
  have hti : ∀ i : Fin (ℓ - 1), (i : ℕ) < ℓ - 2 → (schubertTrunc α i : ℕ) = (i : ℕ) :=
    fun i hi ↦ by simpa [val_schubertTrunc] using hinit ⟨i.1, hi⟩
  let fm : Fin (ℓ - 1) ↪o Fin (m - 1) → ℕ := fun β ↦ (β ⟨ℓ - 2, by omega⟩ : ℕ)
  have h_inj : ∀ β₁ ∈ Finset.Iic (schubertTrunc α), ∀ β₂ ∈ Finset.Iic (schubertTrunc α),
      fm β₁ = fm β₂ → β₁ = β₂ := fun β₁ hβ₁ β₂ hβ₂ hEq ↦ DFunLike.ext _ _ fun i ↦ Fin.ext <| by
    by_cases hi : (i : ℕ) < ℓ - 2
    · have := Grassmannian.val_le_orderEmbedding_apply β₁ i
      have h2 := Fin.le_iff_val_le_val.mp ((Finset.mem_Iic.mp hβ₁) i)
      have := Grassmannian.val_le_orderEmbedding_apply β₂ i
      have h4 := Fin.le_iff_val_le_val.mp ((Finset.mem_Iic.mp hβ₂) i); rw [hti i hi] at h2 h4; omega
    · have heq : i = ⟨ℓ - 2, by omega⟩ := Fin.ext (by
        have hi' := i.isLt; change (i : ℕ) = ℓ - 2; omega)
      rw [heq]; exact hEq
  have hdim : ∀ β ∈ Finset.Iic (schubertTrunc α),
      Grassmannian.schubertDim β = fm β - (ℓ - 2) := fun β hβ ↦ by
    rw [Grassmannian.schubertDim_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨ℓ - 2, by omega⟩ : Fin (ℓ - 1)))]
    have hzero : ∑ i ∈ Finset.univ.erase (⟨ℓ - 2, by omega⟩ : Fin (ℓ - 1)),
        ((β i : ℕ) - (i : ℕ)) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hne : (i : ℕ) ≠ ℓ - 2 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hlt : (i : ℕ) < ℓ - 2 := by have := i.isLt; omega
      have := Grassmannian.val_le_orderEmbedding_apply β i
      have h2 := Fin.le_iff_val_le_val.mp ((Finset.mem_Iic.mp hβ) i); rw [hti i hlt] at h2; omega
    rw [hzero, add_zero]
  have himg : (Finset.Iic (schubertTrunc α)).image fm ⊆
      Finset.Icc (ℓ - 2) (α ⟨ℓ - 2, by omega⟩ : ℕ) := by
    rintro _ hb'; rcases Finset.mem_image.mp hb' with ⟨β, hβ, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Grassmannian.val_le_orderEmbedding_apply β ⟨ℓ - 2, by omega⟩, by
      have := Fin.le_iff_val_le_val.mp ((Finset.mem_Iic.mp hβ) ⟨ℓ - 2, by omega⟩)
      rwa [val_schubertTrunc] at this⟩
  have hcard : (Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) : ℝ) ≤
      ∑ t ∈ Finset.range ((α ⟨ℓ - 2, by omega⟩ : ℕ) - (ℓ - 2) + 1), (q : ℝ) ^ t := by
    rw [Grassmannian.natCard_schubertSubvariety]; push_cast
    rw [Finset.sum_congr rfl (fun β hβ ↦ by rw [hdim β hβ]),
      ← Finset.sum_image (f := fun x ↦ (q : ℝ) ^ (x - (ℓ - 2))) h_inj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦
      pow_nonneg hq0.le _).trans_eq ?_
    exact Finset.sum_bij (fun b' _ ↦ b' - (ℓ - 2))
      (fun b' hb' ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb'; omega))
      (fun b₁ hb₁ b₂ hb₂ h ↦ by
        have := Finset.mem_Icc.mp hb₁; have := Finset.mem_Icc.mp hb₂; omega)
      (fun t ht ↦ ⟨ℓ - 2 + t, Finset.mem_Icc.mpr
        ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have hdt : Grassmannian.schubertDim (schubertTrunc α) =
      (α ⟨ℓ - 2, by omega⟩ : ℕ) - (ℓ - 2) := by
    rw [hdim (schubertTrunc α) (Finset.mem_Iic.mpr le_rfl)]; simp [fm]
  have hdα : m - ℓ + ((α ⟨ℓ - 2, by omega⟩ : ℕ) - (ℓ - 2) + 1) =
      Grassmannian.schubertDim α + 1 := by
    have := schubertDim_schubertTrunc_add_of_last_eq (by omega) α hlast; omega
  have hgeom : ∑ t ∈ Finset.range ((α ⟨ℓ - 2, by omega⟩ : ℕ) - (ℓ - 2) + 1), (q : ℝ) ^ t <
      (q : ℝ) ^ ((α ⟨ℓ - 2, by omega⟩ : ℕ) - (ℓ - 2) + 1) / ((q : ℝ) - 1) := by
    rw [geom_sum_eq hq1.ne']; exact div_lt_div_of_pos_right (sub_one_lt _) (sub_pos.mpr hq1)
  refine ((mul_le_mul_of_nonneg_left hcard (pow_nonneg hq0.le _)).trans_lt
    (mul_lt_mul_of_pos_left hgeom (pow_pos hq0 _))).trans_eq ?_
  rw [mul_div_assoc', ← pow_add, hdα, pow_succ, mul_div_assoc]

/-- Theorem `\label{ineq:prel}` (in `ℝ`): for `α` non-consecutive with `α_{ℓ - 1} = m - 1` and
`q > q₀(ℓ)`, `q^{α_{k+1} - α_k - 1}(|Ω_α| - q^{ℓ - k}|Ω_{α'}|) >
q^{δ(α')} + q^{m - ℓ}|Ω_{\widecheck{α}}| - q^{δ(α)}`. -/
theorem thm_ineq_prel_real {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ)) :
    (Fintype.card K : ℝ) ^ Grassmannian.schubertDim (schubertStepPred α hnc) +
        (Fintype.card K : ℝ) ^ (m - ℓ) *
          (Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) : ℝ) -
        (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α <
      (Fintype.card K : ℝ) ^
          ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
            (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        ((Nat.card (Grassmannian.schubertSubvariety b α) : ℝ) -
          (Fintype.card K : ℝ) ^ (ℓ - (lastGapIndex α + 1)) *
            (Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc)) : ℝ)) := by
  have hℓ := two_le_of_not_isConsecutive hnc; have hℓ1 : 1 ≤ ℓ := by omega
  have hq_gt_2 := (thresholdQ₀_ge_two hℓ).trans_lt hq
  have hq_ge_3 : 3 ≤ Fintype.card K := by
    have : 2 < Fintype.card K := by exact_mod_cast hq_gt_2
    omega
  have hq0 : (0 : ℝ) < (Fintype.card K : ℝ) := by positivity
  have hq1 : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card K)
  have hle_step := card_schubertSubvariety_stepPred_le b α hnc
  by_cases hcond : lastGapIndex α < ℓ - 2 ∨ ∃ j : Fin (ℓ - 2), (α ⟨j.1, by omega⟩ : ℕ) ≠ j.1
  · have h_lhs_sharp := Nat.cast_le (α := ℝ).mpr (lemma_lb_part_b_sharp b α hnc hcond)
    push_cast [Nat.cast_sub hle_step] at h_lhs_sharp
    have hmul := mul_lt_mul_of_pos_left
      (natCard_schubertSubvariety_lt_pow_mul_pow_schubertDim (truncBasis b)
        (by omega : 1 ≤ ℓ - 1) (schubertTrunc α)) (pow_pos hq0 (m - ℓ))
    have hdim_eq : (Fintype.card K : ℝ) ^ (m - ℓ) *
        (((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1)) ^ (ℓ - 1) *
          (Fintype.card K : ℝ) ^ Grassmannian.schubertDim (schubertTrunc α)) =
        ((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1)) ^ (ℓ - 1) *
          (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α := by
      rw [← mul_left_comm, ← pow_add, add_comm (m - ℓ),
        schubertDim_schubertTrunc_add_of_last_eq hℓ1 α hlast]
    rw [hdim_eq] at hmul
    have h2 := mul_lt_mul_of_pos_right (pow_div_sub_one_lt_two_of_gt_thresholdQ₀ hℓ hq)
      (pow_pos hq0 (Grassmannian.schubertDim α))
    linarith
  · push Not at hcond; rcases hcond with ⟨hk₀_ge, hinit⟩
    have hk₀_eq : lastGapIndex α = ℓ - 2 := by have := lastGapIndex_add_one_lt hnc; omega
    have h_lhs_always := Nat.cast_le (α := ℝ).mpr (lemma_lb_part_b b α hnc)
    push_cast [Nat.cast_sub hle_step] at h_lhs_always
    have hmul_trunc := natCard_trunc_exceptional_lt b hℓ α hlast hinit
    have hdim_α' : Grassmannian.schubertDim (schubertStepPred α hnc) + 1 =
        Grassmannian.schubertDim α := by
      have h1 := schubertDim_schubertStepPred_add α hnc
      rw [hk₀_eq, show ℓ - (ℓ - 2 + 1) = 1 by omega] at h1; exact h1
    have hpow_α' : (Fintype.card K : ℝ) ^ Grassmannian.schubertDim (schubertStepPred α hnc) =
        (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α / (Fintype.card K : ℝ) := by
      rw [← hdim_α', pow_succ, mul_div_cancel_right₀ _ hq0.ne']
    have hcoeff : 1 / (Fintype.card K : ℝ) +
        ((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1) - 1) < 1 := by
      have hq3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq_ge_3
      have hqm : 0 < (Fintype.card K : ℝ) - 1 := sub_pos.mpr hq1
      have h1 := one_div_le_one_div_of_le (by norm_num) hq3
      have h2 : (Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1) - 1 =
          1 / ((Fintype.card K : ℝ) - 1) := by field_simp [hqm.ne']; ring
      have h3 := one_div_le_one_div_of_le (by norm_num)
        (by linarith : (2 : ℝ) ≤ (Fintype.card K : ℝ) - 1)
      linarith
    have hbound : (Fintype.card K : ℝ) ^ Grassmannian.schubertDim (schubertStepPred α hnc) +
        (Fintype.card K : ℝ) ^ (m - ℓ) *
          (Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) : ℝ) -
        (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α <
        (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α := by
      calc _ < (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α / (Fintype.card K : ℝ) +
            (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α *
              ((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1)) -
            (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α := by rw [hpow_α']; linarith
        _ = (1 / (Fintype.card K : ℝ) +
              ((Fintype.card K : ℝ) / ((Fintype.card K : ℝ) - 1) - 1)) *
            (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α := by ring
        _ < 1 * (Fintype.card K : ℝ) ^ Grassmannian.schubertDim α :=
            mul_lt_mul_of_pos_right hcoeff (pow_pos hq0 _)
        _ = _ := one_mul _
    exact hbound.trans_le h_lhs_always

/-- Theorem `\label{ineq:prel}` (in `ℕ`): for `α` non-consecutive with `α_{ℓ - 1} = m - 1` and
`q > q₀(ℓ)`, `q^{δ(α')} + q^{m - ℓ}|Ω_{\widecheck{α}}| - q^{δ(α)} <
q^{α_{k+1} - α_k - 1}(|Ω_α| - q^{ℓ - k}|Ω_{α'}|)`. -/
theorem thm_ineq_prel {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    (hq : thresholdQ₀ ℓ < (Fintype.card K : ℝ)) :
    Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc) +
        Fintype.card K ^ (m - ℓ) *
          Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) -
        Fintype.card K ^ Grassmannian.schubertDim α <
      Fintype.card K ^ ((α ⟨lastGapIndex α + 1, lastGapIndex_add_one_lt hnc⟩ : ℕ) -
          (α ⟨lastGapIndex α, Nat.lt_of_succ_lt (lastGapIndex_add_one_lt hnc)⟩ : ℕ) - 1) *
        (Nat.card (Grassmannian.schubertSubvariety b α) -
          Fintype.card K ^ (ℓ - (lastGapIndex α + 1)) *
            Nat.card (Grassmannian.schubertSubvariety (truncBasis b)
              (schubertStepPred α hnc))) := by
  have h1 : Fintype.card K ^ Grassmannian.schubertDim α ≤
      Fintype.card K ^ Grassmannian.schubertDim (schubertStepPred α hnc) +
        Fintype.card K ^ (m - ℓ) *
          Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) :=
    le_trans (pow_schubertDim_le_pow_mul_natCard_trunc b
      (Nat.lt_trans Nat.zero_lt_one (two_le_of_not_isConsecutive hnc)) α hlast)
      (Nat.le_add_left _ _)
  have h2 := card_schubertSubvariety_stepPred_le b α hnc
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  exact thm_ineq_prel_real b α hnc hlast hq

end ThresholdAndPrelimIneq

end Papers.arxiv_2603_14247
