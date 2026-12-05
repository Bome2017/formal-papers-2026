module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.ReasonableDist

/-!
# The Influence Preservation Lemma (Section 3 & Appendix A)

This module proves Lemmas A.3–A.5 and the **Influence Preservation Lemma** (Lemma 3.2,
`influence_preservation_lemma`, together with its uniform version
`uniform_influence_preservation_lemma`) from Demian Banakh and Katzper Michno,
*Boolean PCSPs through the lens of Fourier Analysis* (`arXiv:2604.22742`).
-/

public section

open scoped BigOperators
open Finset Cslib.BitString

namespace Papers.arxiv_2604_22742

private theorem weight_flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (x i = false ∧ weight (flipBit x i) = weight x + 1) ∨
    (x i = true ∧ weight (flipBit x i) + 1 = weight x) := by
  have hsum (y : Fin n → Bool) : weight y =
      (if y i = true then 1 else 0) +
        ∑ j ∈ Finset.univ.erase i, if y j = true then 1 else 0 := by
    simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hrest : ∑ j ∈ Finset.univ.erase i, (if flipBit x i j = true then 1 else 0) =
      ∑ j ∈ Finset.univ.erase i, (if x j = true then 1 else 0) :=
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.1 hj).1]
  rw [hsum (flipBit x i), hsum x, hrest]
  cases hx : x i <;> simp [hx] <;> omega

/-- Minor map identifying the last two coordinates `m` and `m + 1` of `Fin (m + 2)`. -/
def pairLastMap (m : ℕ) : Fin (m + 2) → Fin (m + 1) :=
  Fin.snoc id (Fin.last m)

private theorem minor_pairLastMap_eq {m : ℕ} (f : (Fin (m + 2) → Bool) → Bool)
    (x : Fin (m + 1) → Bool) :
    minor f (pairLastMap m) x = f (Fin.snoc x (x (Fin.last m))) := by
  simp only [minor, pairLastMap]; congr 1; funext i
  refine Fin.lastCases (by simp) (fun j => by simp) i

/-- Step 5 of Lemma A.3: upper-bounding `Ω_{m+1}(E2)` in terms of `Inf_{m+1}[f]`. -/
private theorem influence_first_step_e2 {Ω : DistFamily} {δ lam₀ α₁ β₁ lam₁ : ℝ} {N₁ m : ℕ}
    (hP1 : IsReasonableParams Ω (min (lam₀ ^ 3 * δ / 16) (1 / 4)) α₁ β₁ lam₁ N₁)
    (hm1 : N₁ ≤ m + 1) (f : (Fin (m + 2) → Bool) → Bool) :
    let i0 : Fin (m + 2) := Fin.castSucc (Fin.last m)
    let i1 : Fin (m + 2) := Fin.last (m + 1)
    let Piv1 : Finset (Fin (m + 2) → Bool) := Finset.univ.filter fun x => f x ≠ f (flipBit x i1)
    let E2 : Finset (Fin (m + 1) → Bool) :=
      Finset.univ.filter fun x => flipBit (Fin.snoc x (x (Fin.last m))) i0 ∈ Piv1
    Ω.prob E2 ≤
      (lam₁ ^ 2)⁻¹ * influence (Ω.weight (m + 2)) (boolReal f) i1 + lam₀ ^ 3 * δ / 16 := by
  classical
  intro i0 i1 Piv1 E2
  have hlam1_pos : 0 < lam₁ := hP1.2.2.2.1
  have hε1_le1 : min (lam₀ ^ 3 * δ / 16) (1 / 4) ≤ lam₀ ^ 3 * δ / 16 := min_le_left _ _
  have hε1_le2 : min (lam₀ ^ 3 * δ / 16) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  let X : Finset (Fin (m + 1) → Bool) := Finset.univ.filter fun x =>
    α₁ * ((m + 1 : ℕ) : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β₁ * ((m + 1 : ℕ) : ℝ)
  have hX_compl : Ω.prob (Finset.univ \ X) ≤ lam₀ ^ 3 * δ / 16 := by
    rw [Ω.prob_compl (Nat.succ_pos m) X]
    have h1 := (hP1.2.2.2.2.2.2 (m + 1) hm1).1
    linarith only [h1, hε1_le1]
  have hsplit : Ω.prob E2 ≤ Ω.prob (E2 ∩ X) + Ω.prob (Finset.univ \ X) := by
    have hsub : E2 ⊆ (E2 ∩ X) ∪ (Finset.univ \ X) := fun x hx => by
      by_cases h : x ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, h⟩)
    exact (Ω.prob_mono hsub).trans (Ω.prob_union_le _ _)
  let g : (Fin (m + 1) → Bool) → (Fin (m + 2) → Bool) := fun x =>
    flipBit (Fin.snoc x (x (Fin.last m))) i0
  have hg_inj : Function.Injective g := fun x₁ x₂ h => by
    have h' : Fin.snoc (α := fun _ => Bool) x₁ (x₁ (Fin.last m)) =
        Fin.snoc (α := fun _ => Bool) x₂ (x₂ (Fin.last m)) := by
      have := congrArg (fun z => flipBit z i0) h
      simpa [g, flipBit_flipBit] using this
    funext k; simpa using congrFun h' k.castSucc
  have hg_wt (x : Fin (m + 1) → Bool) :
      weight (g x) = weight x ∨ weight (g x) = weight x + 1 := by
    have h2 : weight (g x) = weight (Fin.snoc (α := fun _ => Bool) x (!(x (Fin.last m)))) := by
      let swap := Equiv.swap i0 i1
      have hcomp : ∀ j : Fin (m + 2),
          g x (swap j) = Fin.snoc (α := fun _ => Bool) x (!(x (Fin.last m))) j := fun j => by
        refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun r => ?_) k) j
        · have : swap i1 = i0 := Equiv.swap_apply_right i0 i1
          simp [g, i1, this, flipBit_eq_update, i0]
        · have : swap i0 = i1 := Equiv.swap_apply_left i0 i1
          have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
          simp [g, i0, this, flipBit_eq_update, hne, i1]
        · have hne0 : r.castSucc.castSucc ≠ i0 := by
            intro h; have := congrArg Fin.val h; simp [i0] at this; omega
          have hne1 : r.castSucc.castSucc ≠ i1 := by
            intro h; have := congrArg Fin.val h; simp [i1] at this; omega
          have hsw : swap r.castSucc.castSucc = r.castSucc.castSucc :=
            Equiv.swap_apply_of_ne_of_ne hne0 hne1
          simp [g, hsw, flipBit_eq_update, hne0]
      simp only [weight]
      refine Finset.card_bij (fun j _ => swap j)
        (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.1 hj).2
          have h := hcomp (swap j); simp only [swap, Equiv.swap_apply_self] at h
          rw [← h]; exact this⟩)
        (fun _ _ _ _ h => swap.injective h)
        (fun j hj => ⟨swap j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.1 hj).2; rw [← hcomp j] at this; exact this⟩,
          Equiv.swap_apply_self _ _ _⟩)
    rw [h2, weight_snoc]; cases x (Fin.last m) <;> simp
  have hE2X : Ω.prob (E2 ∩ X) ≤ (lam₁ ^ 2)⁻¹ * Ω.prob Piv1 := by
    calc Ω.prob (E2 ∩ X)
        ≤ ∑ x ∈ E2 ∩ X, (lam₁ ^ 2)⁻¹ * Ω.weight (m + 2) (g x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxx := (Finset.mem_filter.1 (Finset.mem_inter.1 hx).2).2
          exact (reasonable_distributions_restrictions hP1 hε1_le2 (by omega : N₁ + 1 ≤ m + 2)
            (g x) x (hg_wt x) (Or.inr hxx)).2
      _ = (lam₁ ^ 2)⁻¹ * ∑ x ∈ E2 ∩ X, Ω.weight (m + 2) (g x) := (Finset.mul_sum _ _ _).symm
      _ = (lam₁ ^ 2)⁻¹ * Ω.prob ((E2 ∩ X).image g) := by
          rw [DistFamily.prob_eq_sum, Finset.sum_image (fun _ _ _ _ h => hg_inj h)]
      _ ≤ (lam₁ ^ 2)⁻¹ * Ω.prob Piv1 := by
          refine mul_le_mul_of_nonneg_left (Ω.prob_mono ?_) (by positivity)
          intro z hz; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
          exact (Finset.mem_filter.1 (Finset.mem_inter.1 hx).1).2
  rw [influence_boolReal_eq_prob]
  linarith only [hsplit, hX_compl, hE2X]

/-- **Lemma A.3** (`appendix/s.influence-preservation-lemma.tex:63-124`):
identifying coordinates `m` and `m + 1` preserves a constant fraction of `Inf_m[f]` minus
a multiple of `Inf_{m+1}[f]`. -/
theorem influence_first_step {Ω : DistFamily} {δ α₀ β₀ lam₀ α₁ β₁ lam₁ : ℝ} {N₀ N₁ m : ℕ}
    (hδ : 0 < δ)
    (hP0 : IsReasonableParams Ω (min (δ / 16) (1 / 4)) α₀ β₀ lam₀ N₀)
    (hP1 : IsReasonableParams Ω (min (lam₀ ^ 3 * δ / 16) (1 / 4)) α₁ β₁ lam₁ N₁)
    (hm : max N₀ N₁ ≤ m + 1)
    (f : (Fin (m + 2) → Bool) → Bool)
    (hinf : δ ≤ influence (Ω.weight (m + 2)) (boolReal f) (Fin.castSucc (Fin.last m))) :
    lam₀ ^ 3 / 4 * δ - (lam₁ ^ 2)⁻¹ * influence (Ω.weight (m + 2)) (boolReal f) (Fin.last (m + 1)) ≤
      influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) (Fin.last m) := by
  classical
  have hlam0_pos : 0 < lam₀ := hP0.2.2.2.1
  have hlam0_lt1 : lam₀ < 1 := hP0.2.2.2.2.1
  have hlam1_pos : 0 < lam₁ := hP1.2.2.2.1
  let ε₀ := min (δ / 16) (1 / 4)
  let ε₁ := min (lam₀ ^ 3 * δ / 16) (1 / 4)
  have hε0_le1 : ε₀ ≤ δ / 16 := min_le_left _ _
  have hε0_le2 : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hε1_le1 : ε₁ ≤ lam₀ ^ 3 * δ / 16 := min_le_left _ _
  have hε1_le2 : ε₁ ≤ 1 / 4 := min_le_right _ _
  let i0 : Fin (m + 2) := Fin.castSucc (Fin.last m)
  let i1 : Fin (m + 2) := Fin.last (m + 1)
  let Piv0 : Finset (Fin (m + 2) → Bool) := Finset.univ.filter fun x => f x ≠ f (flipBit x i0)
  let Piv1 : Finset (Fin (m + 2) → Bool) := Finset.univ.filter fun x => f x ≠ f (flipBit x i1)
  let Same : Finset (Fin (m + 2) → Bool) := Finset.univ.filter fun x => x i0 = x i1
  let Diff : Finset (Fin (m + 2) → Bool) := Finset.univ.filter fun x => x i0 ≠ x i1
  let V : Finset (Fin (m + 2) → Bool) := Finset.univ.filter fun x =>
    α₀ * ((m + 2 : ℕ) : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β₀ * ((m + 2 : ℕ) : ℝ)
  let W : Finset (Fin (m + 2) → Bool) := Finset.univ.filter fun x =>
    α₀ * ((m + 2 : ℕ) : ℝ) + 1 ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β₀ * ((m + 2 : ℕ) : ℝ) - 1
  -- Step 1: `Inf_{m}(f^π) ≥ Pr_x[snoc x (x_m) ∈ Piv0] - Pr_x[flip(snoc x (x_m), i0) ∈ Piv1]`.
  let E1 : Finset (Fin (m + 1) → Bool) :=
    Finset.univ.filter fun x => Fin.snoc x (x (Fin.last m)) ∈ Piv0
  let E2 : Finset (Fin (m + 1) → Bool) :=
    Finset.univ.filter fun x => flipBit (Fin.snoc x (x (Fin.last m))) i0 ∈ Piv1
  let Epiv : Finset (Fin (m + 1) → Bool) := Finset.univ.filter fun x =>
    minor f (pairLastMap m) x ≠ minor f (pairLastMap m) (flipBit x (Fin.last m))
  have hsub_piv : E1 \ E2 ⊆ Epiv := by
    intro x hx
    have h1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
    have h2 : flipBit (Fin.snoc x (x (Fin.last m))) i0 ∉ Piv1 := fun hmem =>
      (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)
    simp only [Piv0, Piv1, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h1 h2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [minor_pairLastMap_eq, minor_pairLastMap_eq]
    have hflip_eq : flipBit (flipBit (Fin.snoc x (x (Fin.last m))) i0) i1 =
        Fin.snoc (flipBit x (Fin.last m)) (flipBit x (Fin.last m) (Fin.last m)) := by
      funext j
      refine Fin.lastCases ?_ (fun k => Fin.lastCases ?_ (fun r => ?_) k) j
      · simp [flipBit_eq_update, i0, i1, (Fin.castSucc_ne_last (Fin.last m)).symm]
      · simp [flipBit_eq_update, i0, i1]
      · have hne1 : r.castSucc.castSucc ≠ i1 := by
          intro h; have := congrArg Fin.val h; simp [i1] at this; omega
        have hne2 : r.castSucc.castSucc ≠ i0 := by
          intro h; have := congrArg Fin.val h; simp [i0] at this; omega
        have hne3 : r.castSucc ≠ Fin.last m := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [flipBit_eq_update, hne1, hne2, hne3]
    rw [← hflip_eq, ← h2]
    exact h1
  have hdiff_lb : Ω.prob E1 - Ω.prob E2 ≤
      influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) (Fin.last m) := by
    rw [influence_boolReal_eq_prob]
    have h1 : Ω.prob E1 ≤ Ω.prob (E1 \ E2) + Ω.prob E2 := by
      have hsub : E1 ⊆ (E1 \ E2) ∪ E2 := fun x hx => by
        by_cases h : x ∈ E2 <;> simp [hx, h]
      exact (Ω.prob_mono hsub).trans (Ω.prob_union_le _ _)
    have h2 : Ω.prob (E1 \ E2) ≤ Ω.prob Epiv := Ω.prob_mono hsub_piv
    linarith
  -- Step 2: `Ω(V \ W) ≤ 2 ε₀ ≤ δ / 8` by flatness.
  have hVW : Ω.prob (V \ W) ≤ 2 * ε₀ := by
    have hnat_layers : V \ W ⊆
        (Finset.univ.filter fun x : Fin (m + 2) → Bool =>
          weight x = Nat.ceil (α₀ * ((m + 2 : ℕ) : ℝ))) ∪
        (Finset.univ.filter fun x : Fin (m + 2) → Bool =>
          weight x = Nat.floor (β₀ * ((m + 2 : ℕ) : ℝ))) := by
      intro x hx
      have hv := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
      have hnw : ¬ (α₀ * ((m + 2 : ℕ) : ℝ) + 1 ≤ (weight x : ℝ) ∧
          (weight x : ℝ) ≤ β₀ * ((m + 2 : ℕ) : ℝ) - 1) := fun hw =>
        (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hlt1 : (weight x : ℝ) < α₀ * ((m + 2 : ℕ) : ℝ) + 1
      · left
        refine ⟨Finset.mem_univ _, ?_⟩
        have hge : Nat.ceil (α₀ * ((m + 2 : ℕ) : ℝ)) ≤ weight x := Nat.ceil_le.2 hv.1
        have hlt_c : (weight x : ℝ) < (Nat.ceil (α₀ * ((m + 2 : ℕ) : ℝ)) : ℝ) + 1 := by
          have := Nat.le_ceil (α₀ * ((m + 2 : ℕ) : ℝ))
          linarith
        have hlt_n : weight x < Nat.ceil (α₀ * ((m + 2 : ℕ) : ℝ)) + 1 := by exact_mod_cast hlt_c
        omega
      · right
        push Not at hlt1
        have hgt2 : β₀ * ((m + 2 : ℕ) : ℝ) - 1 < (weight x : ℝ) := by
          by_contra hle; push Not at hle; exact hnw ⟨hlt1, hle⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        have hle : weight x ≤ Nat.floor (β₀ * ((m + 2 : ℕ) : ℝ)) :=
          Nat.le_floor hv.2
        have hgt_f : (Nat.floor (β₀ * ((m + 2 : ℕ) : ℝ)) : ℝ) - 1 < (weight x : ℝ) := by
          have := Nat.floor_le
            (mul_nonneg (le_trans hP0.1 hP0.2.1) (Nat.cast_nonneg (m + 2)))
          linarith only [this, hgt2]
        have hgt_n : Nat.floor (β₀ * ((m + 2 : ℕ) : ℝ)) < weight x + 1 := by
          have : (Nat.floor (β₀ * ((m + 2 : ℕ) : ℝ)) : ℝ) < ((weight x + 1 : ℕ) : ℝ) := by
            conv_rhs => rw [Nat.cast_succ]
            linarith only [hgt_f]
          exact_mod_cast this
        omega
    calc Ω.prob (V \ W)
        ≤ Ω.prob ((Finset.univ.filter fun x : Fin (m + 2) → Bool =>
            weight x = Nat.ceil (α₀ * ((m + 2 : ℕ) : ℝ))) ∪
          (Finset.univ.filter fun x : Fin (m + 2) → Bool =>
            weight x = Nat.floor (β₀ * ((m + 2 : ℕ) : ℝ)))) := Ω.prob_mono hnat_layers
      _ ≤ Ω.prob (Finset.univ.filter fun x : Fin (m + 2) → Bool =>
            weight x = Nat.ceil (α₀ * ((m + 2 : ℕ) : ℝ))) +
          Ω.prob (Finset.univ.filter fun x : Fin (m + 2) → Bool =>
            weight x = Nat.floor (β₀ * ((m + 2 : ℕ) : ℝ))) := Ω.prob_union_le _ _
      _ ≤ ε₀ + ε₀ := add_le_add ((hP0.2.2.2.2.2.2 (m + 2) (by omega)).2.1 _).le
            ((hP0.2.2.2.2.2.2 (m + 2) (by omega)).2.1 _).le
      _ = 2 * ε₀ := by ring
  -- Step 3: `Ω(V ∩ Same ∩ Piv0) ≥ lam₀ * (5 / 16) * δ`.
  have hSame_lb : lam₀ * (5 / 16 * δ) ≤ Ω.prob (V ∩ Same ∩ Piv0) := by
    have hV_compl : Ω.prob (Finset.univ \ V) ≤ ε₀ := by
      rw [Ω.prob_compl (by omega) V]
      have := (hP0.2.2.2.2.2.2 (m + 2) (by omega)).1
      linarith
    have hVPiv : 15 / 16 * δ ≤ Ω.prob (V ∩ Piv0) := by
      have h1 : Ω.prob Piv0 ≤ Ω.prob (V ∩ Piv0) + Ω.prob (Finset.univ \ V) := by
        have hsub : Piv0 ⊆ (V ∩ Piv0) ∪ (Finset.univ \ V) := fun x hx => by
          by_cases h : x ∈ V <;> simp [hx, h]
        exact (Ω.prob_mono hsub).trans (Ω.prob_union_le _ _)
      rw [influence_boolReal_eq_prob] at hinf
      linarith
    have hpart : Ω.prob (V ∩ Piv0) = Ω.prob (V ∩ Same ∩ Piv0) + Ω.prob (V ∩ Diff ∩ Piv0) := by
      have hdisj : Disjoint (V ∩ Same ∩ Piv0) (V ∩ Diff ∩ Piv0) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        have hs := (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 h1).1).2).2
        have hd := (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 h2).1).2).2
        exact hd hs
      rw [DistFamily.prob_eq_sum, DistFamily.prob_eq_sum, DistFamily.prob_eq_sum,
        ← Finset.sum_union hdisj]
      congr 1
      ext x
      simp only [Finset.mem_inter, Finset.mem_union, Same, Diff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    by_cases hcase : 15 / 32 * δ ≤ Ω.prob (V ∩ Same ∩ Piv0)
    · nlinarith
    · have hDiff : 15 / 32 * δ ≤ Ω.prob (V ∩ Diff ∩ Piv0) := by linarith
      have hWDiff : 5 / 16 * δ ≤ Ω.prob (W ∩ Diff ∩ Piv0) := by
        have hsub : V ∩ Diff ∩ Piv0 ⊆ (W ∩ Diff ∩ Piv0) ∪ (V \ W) := fun x hx => by
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
          by_cases hw : x ∈ W <;> tauto
        have := (Ω.prob_mono hsub).trans (Ω.prob_union_le _ _)
        linarith
      -- Flipping `i0` maps `W ∩ Diff ∩ Piv0` injectively into `V ∩ Same ∩ Piv0` (ratio `≥ lam₀`).
      have hmap : lam₀ * Ω.prob (W ∩ Diff ∩ Piv0) ≤ Ω.prob (V ∩ Same ∩ Piv0) := by
        rw [DistFamily.prob_eq_sum, Finset.mul_sum]
        have hinj : Set.InjOn (fun x : Fin (m + 2) → Bool => flipBit x i0) ↑(W ∩ Diff ∩ Piv0) := by
          intro x₁ _ x₂ _ h
          have := congrArg (fun z => flipBit z i0) h
          simpa [flipBit_flipBit] using this
        have himg_sub : (W ∩ Diff ∩ Piv0).image (fun x => flipBit x i0) ⊆ V ∩ Same ∩ Piv0 := by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
          have ⟨hxWD, hxP⟩ := Finset.mem_inter.1 hx
          have ⟨hxW, hxD⟩ := Finset.mem_inter.1 hxWD
          have hw_flip : weight (flipBit x i0) = weight x + 1 ∨
              weight (flipBit x i0) + 1 = weight x := by
            rcases weight_flipBit x i0 with ⟨_, h⟩ | ⟨_, h⟩
            · exact Or.inl h
            · exact Or.inr h
          have hW_b := (Finset.mem_filter.1 hxW).2
          have hV_z : flipBit x i0 ∈ V := by
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
            · rcases hw_flip with h | h
              · have : (weight (flipBit x i0) : ℝ) = (weight x : ℝ) + 1 := by exact_mod_cast h
                linarith
              · have : (weight (flipBit x i0) : ℝ) + 1 = (weight x : ℝ) := by exact_mod_cast h
                linarith
            · rcases hw_flip with h | h
              · have : (weight (flipBit x i0) : ℝ) = (weight x : ℝ) + 1 := by exact_mod_cast h
                linarith
              · have : (weight (flipBit x i0) : ℝ) + 1 = (weight x : ℝ) := by exact_mod_cast h
                linarith
          have hSame_z : flipBit x i0 ∈ Same := by
            have hne01 : i0 ≠ i1 := by
              intro h; have := congrArg Fin.val h; simp [i0, i1] at this
            have hxd := (Finset.mem_filter.1 hxD).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            simp only [flipBit_eq_update, Function.update_self, Function.update_of_ne hne01.symm]
            cases h0 : x i0 <;> cases h1 : x i1 <;> simp_all
          have hPiv_z : flipBit x i0 ∈ Piv0 := by
            have hxp := (Finset.mem_filter.1 hxP).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            simpa [flipBit_flipBit] using hxp.symm
          exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hV_z, hSame_z⟩, hPiv_z⟩
        calc ∑ x ∈ W ∩ Diff ∩ Piv0, lam₀ * Ω.weight (m + 2) x
            ≤ ∑ x ∈ W ∩ Diff ∩ Piv0, Ω.weight (m + 2) (flipBit x i0) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxW := (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1).2
              have hw_flip : weight (flipBit x i0) = weight x + 1 ∨
                  weight (flipBit x i0) + 1 = weight x := by
                rcases weight_flipBit x i0 with ⟨_, h⟩ | ⟨_, h⟩
                · exact Or.inl h
                · exact Or.inr h
              exact ((hP0.2.2.2.2.2.2 (m + 2) (by omega)).2.2.1 x (flipBit x i0)
                (by linarith) (by linarith) hw_flip).1.le
          _ = Ω.prob ((W ∩ Diff ∩ Piv0).image fun x => flipBit x i0) :=
              (Finset.sum_image hinj).symm
          _ ≤ Ω.prob (V ∩ Same ∩ Piv0) := Ω.prob_mono himg_sub
      nlinarith
  -- Step 4: `Ω_{m+1}(E1) ≥ lam₀^2 * Ω_{m+2}(V ∩ Same ∩ Piv0) ≥ lam₀^3 * (5 / 16) * δ`.
  have hE1_lb : lam₀ ^ 3 * (5 / 16 * δ) ≤ Ω.prob E1 := by
    have hstep : lam₀ ^ 2 * Ω.prob (V ∩ Same ∩ Piv0) ≤ Ω.prob E1 := by
      rw [DistFamily.prob_eq_sum, Finset.mul_sum]
      have hinj : Set.InjOn (Fin.init : (Fin (m + 2) → Bool) → Fin (m + 1) → Bool)
          ↑(V ∩ Same ∩ Piv0) := by
        intro x₁ hx₁ x₂ hx₂ hinit
        have hs1 := (Finset.mem_filter.1
          (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hx₁)).1).2).2
        have hs2 := (Finset.mem_filter.1
          (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_coe.1 hx₂)).1).2).2
        have hlast : x₁ i1 = x₂ i1 := by
          rw [← hs1, ← hs2]
          exact congrFun hinit (Fin.last m)
        rw [← Fin.snoc_init_self x₁, ← Fin.snoc_init_self x₂, hinit, hlast]
      have himg_sub : (V ∩ Same ∩ Piv0).image Fin.init ⊆ E1 := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        have hs := (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2).2
        have hp := (Finset.mem_inter.1 hx).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        have hsnoc : Fin.snoc (Fin.init x) (Fin.init x (Fin.last m)) = x := by
          have : Fin.init x (Fin.last m) = x i1 := hs
          rw [this]; exact Fin.snoc_init_self x
        rwa [hsnoc]
      calc ∑ x ∈ V ∩ Same ∩ Piv0, lam₀ ^ 2 * Ω.weight (m + 2) x
          ≤ ∑ x ∈ V ∩ Same ∩ Piv0, Ω.weight (m + 1) (Fin.init x) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxv := (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1).2
            have hwt' : weight x = weight (Fin.init x) +
                if x (Fin.last (m + 1)) = true then 1 else 0 := by
              conv_lhs => rw [← Fin.snoc_init_self x]
              exact weight_snoc (Fin.init x) (x (Fin.last (m + 1)))
            have hwt : weight x = weight (Fin.init x) ∨ weight x = weight (Fin.init x) + 1 := by
              rw [hwt']; cases x (Fin.last (m + 1)) <;> simp
            exact (reasonable_distributions_restrictions hP0 hε0_le2 (by omega : N₀ + 1 ≤ m + 2)
              x (Fin.init x) hwt (Or.inl hxv)).1
        _ = Ω.prob ((V ∩ Same ∩ Piv0).image Fin.init) := (Finset.sum_image hinj).symm
        _ ≤ Ω.prob E1 := Ω.prob_mono himg_sub
    have : lam₀ ^ 3 * (5 / 16 * δ) = lam₀ ^ 2 * (lam₀ * (5 / 16 * δ)) := by ring
    rw [this]
    exact (mul_le_mul_of_nonneg_left hSame_lb (by positivity)).trans hstep
  -- Step 5: `Ω_{m+1}(E2) ≤ lam₁⁻² * Inf_{m+1}[f] + lam₀^3 * δ / 16`.
  have hE2_ub : Ω.prob E2 ≤
      (lam₁ ^ 2)⁻¹ * influence (Ω.weight (m + 2)) (boolReal f) i1 + lam₀ ^ 3 * δ / 16 :=
    influence_first_step_e2 hP1 (le_trans (le_max_right _ _) hm) f
  linarith only [hdiff_lb, hE1_lb, hE2_ub]

/-- **Lemma A.4** (`appendix/s.influence-preservation-lemma.tex:126-178`):
if `I^Ω[f] ≤ γ (m + 2)`, then the discrete derivative `h(x) = [f^π(x0) ≠ f^π(x1)]`
satisfies `I^Ω[h] ≤ ζ m`. -/
theorem derivative_small_totalInfluence {Ω : DistFamily} {ζ α₀ β₀ lam₀ α₁ β₁ lam₁ : ℝ}
    {N₀ N₁ m : ℕ} (hζ : 0 < ζ)
    (hP0 : IsReasonableParams Ω (min (ζ / 4) (1 / 4)) α₀ β₀ lam₀ N₀)
    (hP1 : IsReasonableParams Ω (min (ζ * lam₀ ^ 2 / 16) (1 / 4)) α₁ β₁ lam₁ N₁)
    (hm_N : max N₀ N₁ ≤ m)
    (hm_big : (8 : ℝ) / (ζ * lam₀ ^ 2) ≤ (m : ℝ))
    (f : (Fin (m + 2) → Bool) → Bool)
    (hI : totalInfluence (Ω.weight (m + 2)) (boolReal f) ≤
      (ζ * lam₀ ^ 2 * lam₁ ^ 2 / 32) * ((m + 2 : ℕ) : ℝ)) :
    let h : (Fin m → Bool) → Bool := fun x =>
      decide (minor f (pairLastMap m) (Fin.snoc x false) ≠
        minor f (pairLastMap m) (Fin.snoc x true))
    totalInfluence (Ω.weight m) (boolReal h) ≤ ζ * (m : ℝ) := by
  classical
  intro h
  have hlam0 : 0 < lam₀ := hP0.2.2.2.1
  have hlam1 : 0 < lam₁ := hP1.2.2.2.1
  have hm_pos : 0 < m := lt_of_lt_of_le hP0.2.2.2.2.2.1 (le_trans (le_max_left _ _) hm_N)
  let ζ₀ := ζ * lam₀ ^ 2 / 4
  -- Step 1: Bound `I^Ω[minor f pairLastMap] ≤ ζ₀ * (m + 1)`.
  let V : Finset (Fin (m + 1) → Bool) := Finset.univ.filter fun z =>
    α₁ * ((m + 1 : ℕ) : ℝ) ≤ (weight z : ℝ) ∧ (weight z : ℝ) ≤ β₁ * ((m + 1 : ℕ) : ℝ)
  have hV_compl : Ω.prob (Finset.univ \ V) ≤ ζ₀ / 4 := by
    rw [Ω.prob_compl (Nat.succ_pos m) V]
    have h1 := (hP1.2.2.2.2.2.2 (m + 1) (by omega)).1
    have h2 : min (ζ * lam₀ ^ 2 / 16) (1 / 4) ≤ ζ₀ / 4 := by
      dsimp only [ζ₀]; exact (min_le_left _ _).trans (by linarith)
    linarith
  have hinf_pi (i : Fin m) :
      influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) i.castSucc ≤
        ζ₀ / 4 + (lam₁ ^ 2)⁻¹ * influence (Ω.weight (m + 2)) (boolReal f) i.castSucc.castSucc := by
    rw [influence_boolReal_eq_prob, influence_boolReal_eq_prob]
    let A := Finset.univ.filter fun z : Fin (m + 1) → Bool =>
      minor f (pairLastMap m) z ≠ minor f (pairLastMap m) (flipBit z i.castSucc)
    let B := Finset.univ.filter fun x : Fin (m + 2) → Bool =>
      f x ≠ f (flipBit x i.castSucc.castSucc)
    have hsplit : Ω.prob A ≤ Ω.prob (A ∩ V) + Ω.prob (Finset.univ \ V) := by
      have hsub : A ⊆ (A ∩ V) ∪ (Finset.univ \ V) := fun z hz => by
        by_cases hmem : z ∈ V <;> simp [hz, hmem]
      exact (Ω.prob_mono hsub).trans (Ω.prob_union_le _ _)
    let emb : (Fin (m + 1) → Bool) → (Fin (m + 2) → Bool) := fun z => Fin.snoc z (z (Fin.last m))
    have hemb_inj : Function.Injective emb := by
      intro z₁ z₂ heq
      funext k
      have := congrFun heq k.castSucc
      simpa [emb] using this
    have hAV : Ω.prob (A ∩ V) ≤ (lam₁ ^ 2)⁻¹ * Ω.prob B := by
      calc Ω.prob (A ∩ V)
          ≤ ∑ z ∈ A ∩ V, (lam₁ ^ 2)⁻¹ * Ω.weight (m + 2) (emb z) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hzv := (Finset.mem_filter.1 (Finset.mem_inter.1 hz).2).2
            have hwt : weight (emb z) = weight z ∨ weight (emb z) = weight z + 1 := by
              simp only [emb, weight_snoc]; cases z (Fin.last m) <;> simp
            exact (reasonable_distributions_restrictions hP1 (min_le_right _ _)
              (by omega : N₁ + 1 ≤ m + 2) (emb z) z hwt (Or.inr hzv)).2
        _ = (lam₁ ^ 2)⁻¹ * Ω.prob ((A ∩ V).image emb) := by
            rw [← Finset.mul_sum, DistFamily.prob_eq_sum,
              Finset.sum_image (fun _ _ _ _ heq => hemb_inj heq)]
        _ ≤ (lam₁ ^ 2)⁻¹ * Ω.prob B := by
            refine mul_le_mul_of_nonneg_left (Ω.prob_mono ?_) (by positivity)
            intro x hx
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
            have hza := (Finset.mem_filter.1 (Finset.mem_inter.1 hz).1).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [minor_pairLastMap_eq, minor_pairLastMap_eq] at hza
            have hcomm : flipBit (emb z) i.castSucc.castSucc =
                Fin.snoc (flipBit z i.castSucc) (flipBit z i.castSucc (Fin.last m)) := by
              funext j
              refine Fin.lastCases ?_ (fun k => ?_) j
              · have hne1 : Fin.last (m + 1) ≠ i.castSucc.castSucc := by
                  intro heq; have := congrArg Fin.val heq; simp at this; omega
                have hne2 : Fin.last m ≠ i.castSucc := by
                  intro heq; have := congrArg Fin.val heq; simp at this; omega
                simp [emb, flipBit_eq_update, hne1, hne2]
              · by_cases hk : k = i.castSucc
                · subst hk; simp [emb, flipBit_eq_update]
                · have hk' : k.castSucc ≠ i.castSucc.castSucc := fun heq =>
                    hk (Fin.castSucc_injective _ heq)
                  simp [emb, flipBit_eq_update, hk, hk']
            rw [hcomm]
            exact hza
    linarith
  have hI_pi : totalInfluence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) ≤
      ζ₀ * ((m + 1 : ℕ) : ℝ) := by
    rw [totalInfluence_eq_sum, Fin.sum_univ_castSucc]
    have hlast :
        influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) (Fin.last m) ≤ 1 :=
      Ω.influence_boolReal_le_one (Nat.succ_pos m) _ _
    have hsum_cast : ∑ i : Fin m,
          influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) i.castSucc ≤
        (m : ℝ) * (ζ₀ / 4) + (lam₁ ^ 2)⁻¹ * totalInfluence (Ω.weight (m + 2)) (boolReal f) := by
      calc ∑ i : Fin m, influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) i.castSucc
          ≤ ∑ i : Fin m, (ζ₀ / 4 + (lam₁ ^ 2)⁻¹ *
              influence (Ω.weight (m + 2)) (boolReal f) i.castSucc.castSucc) :=
            Finset.sum_le_sum fun i _ => hinf_pi i
        _ = (m : ℝ) * (ζ₀ / 4) + (lam₁ ^ 2)⁻¹ *
              ∑ i : Fin m, influence (Ω.weight (m + 2)) (boolReal f) i.castSucc.castSucc := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ (m : ℝ) * (ζ₀ / 4) + (lam₁ ^ 2)⁻¹ * totalInfluence (Ω.weight (m + 2)) (boolReal f) := by
            gcongr
            rw [totalInfluence_eq_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
            have h1 := Ω.influence_boolReal_nonneg f (Fin.castSucc (Fin.last m))
            have h2 := Ω.influence_boolReal_nonneg f (Fin.last (m + 1))
            linarith
    have h1_le : (1 : ℝ) ≤ (ζ₀ / 2) * ((m + 1 : ℕ) : ℝ) := by
      have hpos : 0 < ζ * lam₀ ^ 2 := by positivity
      have h8 := (div_le_iff₀ hpos).1 hm_big
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      dsimp only [ζ₀]; nlinarith
    have h2_le : (lam₁ ^ 2)⁻¹ * totalInfluence (Ω.weight (m + 2)) (boolReal f) ≤
        (ζ₀ / 4) * ((m + 1 : ℕ) : ℝ) := by
      have hstep : (lam₁ ^ 2)⁻¹ * totalInfluence (Ω.weight (m + 2)) (boolReal f) ≤
          (ζ * lam₀ ^ 2 / 32) * ((m + 2 : ℕ) : ℝ) := by
        calc (lam₁ ^ 2)⁻¹ * totalInfluence (Ω.weight (m + 2)) (boolReal f)
            ≤ (lam₁ ^ 2)⁻¹ * ((ζ * lam₀ ^ 2 * lam₁ ^ 2 / 32) * ((m + 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hI (by positivity)
          _ = (ζ * lam₀ ^ 2 / 32) * ((m + 2 : ℕ) : ℝ) := by field_simp
      have hm1 : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hpos : 0 ≤ ζ * lam₀ ^ 2 := by positivity
      dsimp only [ζ₀]; nlinarith
    have h3_le : (m : ℝ) * (ζ₀ / 4) ≤ (ζ₀ / 4) * ((m + 1 : ℕ) : ℝ) := by
      have hζ0 : 0 ≤ ζ₀ := by positivity
      push_cast; nlinarith
    linarith
  -- Step 2: Bound `I^Ω[h] ≤ (ζ / 2) m + lam₀⁻² * I^Ω[minor f pairLastMap]`.
  let W : Finset (Fin m → Bool) := Finset.univ.filter fun z =>
    α₀ * (m : ℝ) ≤ (weight z : ℝ) ∧ (weight z : ℝ) ≤ β₀ * (m : ℝ)
  have hW_compl : Ω.prob (Finset.univ \ W) ≤ ζ / 4 := by
    rw [Ω.prob_compl hm_pos W]
    have h1 := (hP0.2.2.2.2.2.2 m (le_trans (le_max_left _ _) hm_N)).1
    have h2 : min (ζ / 4) (1 / 4) ≤ ζ / 4 := min_le_left _ _
    linarith
  have hinf_h (i : Fin m) :
      influence (Ω.weight m) (boolReal h) i ≤
        ζ / 4 + (lam₀ ^ 2)⁻¹ *
          influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) i.castSucc := by
    rw [influence_boolReal_eq_prob, influence_boolReal_eq_prob]
    let A := Finset.univ.filter fun x : Fin m → Bool => h x ≠ h (flipBit x i)
    let B := Finset.univ.filter fun z : Fin (m + 1) → Bool =>
      minor f (pairLastMap m) z ≠ minor f (pairLastMap m) (flipBit z i.castSucc)
    have hsplit : Ω.prob A ≤ Ω.prob (A ∩ W) + Ω.prob (Finset.univ \ W) := by
      have hsub : A ⊆ (A ∩ W) ∪ (Finset.univ \ W) := fun x hx => by
        by_cases hmem : x ∈ W <;> simp [hx, hmem]
      exact (Ω.prob_mono hsub).trans (Ω.prob_union_le _ _)
    have hAW : Ω.prob (A ∩ W) ≤ (lam₀ ^ 2)⁻¹ * Ω.prob B := by
      -- For every `x ∈ A`, at least one of `Fin.snoc x false` or `Fin.snoc x true` lies in `B`.
      have hex_b (x : Fin m → Bool) (hx : x ∈ A) :
          Fin.snoc x false ∈ B ∨ Fin.snoc x true ∈ B := by
        by_contra hneither
        push Not at hneither
        have hxa := (Finset.mem_filter.1 hx).2
        have h0 : minor f (pairLastMap m) (Fin.snoc x false) =
            minor f (pairLastMap m) (flipBit (Fin.snoc x false) i.castSucc) := by
          by_contra hne; exact hneither.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
        have h1 : minor f (pairLastMap m) (Fin.snoc x true) =
            minor f (pairLastMap m) (flipBit (Fin.snoc x true) i.castSucc) := by
          by_contra hne; exact hneither.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
        have hcomm (b : Bool) : flipBit (Fin.snoc x b) i.castSucc = Fin.snoc (flipBit x i) b := by
          funext j
          refine Fin.lastCases ?_ (fun k => ?_) j
          · have hne : Fin.last m ≠ i.castSucc := by
              intro heq; have := congrArg Fin.val heq; simp at this; omega
            simp [flipBit_eq_update, hne]
          · by_cases hk : k = i
            · subst hk; simp [flipBit_eq_update]
            · have hk' : k.castSucc ≠ i.castSucc := fun heq => hk (Fin.castSucc_injective _ heq)
              simp [flipBit_eq_update, hk, hk']
        rw [hcomm false] at h0
        rw [hcomm true] at h1
        apply hxa
        simp only [h, h0, h1]
      -- Pick witness bit `b(x)` so `x ↦ Fin.snoc x (b x)` is injective into `B`.
      let pick (x : Fin m → Bool) : Fin (m + 1) → Bool :=
        if Fin.snoc x false ∈ B then Fin.snoc x false else Fin.snoc x true
      have hpick_inj : Function.Injective pick := by
        intro x₁ x₂ heq
        funext k
        have h := congrFun heq k.castSucc
        dsimp only [pick] at h
        split_ifs at h <;> simpa using h
      calc Ω.prob (A ∩ W)
          ≤ ∑ x ∈ A ∩ W, (lam₀ ^ 2)⁻¹ * Ω.weight (m + 1) (pick x) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxw := (Finset.mem_filter.1 (Finset.mem_inter.1 hx).2).2
            have hwt : weight (pick x) = weight x ∨ weight (pick x) = weight x + 1 := by
              dsimp only [pick]; split_ifs <;> simp [weight_snoc]
            exact (reasonable_distributions_restrictions hP0 (min_le_right _ _)
              (by omega : N₀ + 1 ≤ m + 1) (pick x) x hwt (Or.inr hxw)).2
        _ = (lam₀ ^ 2)⁻¹ * Ω.prob ((A ∩ W).image pick) := by
            rw [← Finset.mul_sum, DistFamily.prob_eq_sum,
              Finset.sum_image (fun _ _ _ _ heq => hpick_inj heq)]
        _ ≤ (lam₀ ^ 2)⁻¹ * Ω.prob B := by
            refine mul_le_mul_of_nonneg_left (Ω.prob_mono ?_) (by positivity)
            intro z hz
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
            dsimp only [pick]
            split_ifs with hb
            · exact hb
            · exact (hex_b x (Finset.mem_inter.1 hx).1).resolve_left hb
    linarith
  calc totalInfluence (Ω.weight m) (boolReal h)
      ≤ ∑ i : Fin m, (ζ / 4 + (lam₀ ^ 2)⁻¹ *
          influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) i.castSucc) :=
        Finset.sum_le_sum fun i _ => hinf_h i
    _ = (m : ℝ) * (ζ / 4) + (lam₀ ^ 2)⁻¹ * ∑ i : Fin m,
          influence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) i.castSucc := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (m : ℝ) * (ζ / 4) + (lam₀ ^ 2)⁻¹ *
          totalInfluence (Ω.weight (m + 1)) (boolReal (minor f (pairLastMap m))) := by
        gcongr
        rw [totalInfluence_eq_sum, Fin.sum_univ_castSucc]
        have := Ω.influence_boolReal_nonneg (minor f (pairLastMap m)) (Fin.last m)
        linarith
    _ ≤ (m : ℝ) * (ζ / 4) + (lam₀ ^ 2)⁻¹ * (ζ₀ * ((m + 1 : ℕ) : ℝ)) := by gcongr
    _ ≤ ζ * (m : ℝ) := by
        have hcancel : (lam₀ ^ 2)⁻¹ * (ζ₀ * ((m + 1 : ℕ) : ℝ)) =
            (ζ / 4) * ((m + 1 : ℕ) : ℝ) := by
          dsimp only [ζ₀]; field_simp
        rw [hcancel]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        push_cast
        nlinarith

/-- **Lemma A.5** (`appendix/s.influence-preservation-lemma.tex:180-213`):
if `E_Ω[h] ≥ δ` and `I^Ω[h] ≤ (δ / 8) * (2 n)`, then `E_{PB^Ω}[h] ≥ C * λ * δ / 8`. -/
theorem pullback_expect_pos {Ω : DistFamily} {C δ α β lam : ℝ} {N n : ℕ}
    (hC : 0 < C) (hδ : 0 < δ)
    (hPB : ∀ x : Fin (2 * n) → Bool, Even (weight x) →
      (pullbackDist Ω).weight (2 * n) x ≥ C * Ω.weight (2 * n) x)
    (hP : IsReasonableParams Ω (min (δ / 4) (1 / 4)) α β lam N)
    (hn : 0 < n) (hN : N ≤ 2 * n)
    (h : (Fin (2 * n) → Bool) → Bool)
    (hexp : δ ≤ distExpect (Ω.weight (2 * n)) (boolReal h))
    (hI : totalInfluence (Ω.weight (2 * n)) (boolReal h) ≤ (δ / 8) * ((2 * n : ℕ) : ℝ)) :
    C * lam * (δ / 8) ≤ distExpect ((pullbackDist Ω).weight (2 * n)) (boolReal h) := by
  classical
  have hlam0 : 0 < lam := hP.2.2.2.1
  have hlam1 : lam < 1 := hP.2.2.2.2.1
  let Ones : Finset (Fin (2 * n) → Bool) := Finset.univ.filter fun x => h x = true
  let EvenS : Finset (Fin (2 * n) → Bool) := Finset.univ.filter fun x => Even (weight x)
  let OddS : Finset (Fin (2 * n) → Bool) := Finset.univ.filter fun x => Odd (weight x)
  have hOnes_ge : δ ≤ Ω.prob Ones := by rwa [← distExpect_boolReal_eq_prob]
  have hPB_ge (S : Finset (Fin (2 * n) → Bool)) (hS : S ⊆ Ones ∩ EvenS) :
      C * Ω.prob S ≤ distExpect ((pullbackDist Ω).weight (2 * n)) (boolReal h) := by
    rw [distExpect_boolReal_eq_prob]
    calc C * Ω.prob S
        = ∑ x ∈ S, C * Ω.weight (2 * n) x := by rw [DistFamily.prob_eq_sum, Finset.mul_sum]
      _ ≤ ∑ x ∈ S, (pullbackDist Ω).weight (2 * n) x := by
          refine Finset.sum_le_sum fun x hx =>
            hPB x (Finset.mem_filter.1 (Finset.mem_inter.1 (hS hx)).2).2
      _ ≤ (pullbackDist Ω).prob Ones :=
          (pullbackDist Ω).prob_mono (hS.trans Finset.inter_subset_left)
  by_cases heven : δ / 2 ≤ Ω.prob (Ones ∩ EvenS)
  · have h1 := hPB_ge (Ones ∩ EvenS) le_rfl
    have h2 : C * (δ / 2) ≤ C * Ω.prob (Ones ∩ EvenS) := mul_le_mul_of_nonneg_left heven hC.le
    have h3 : C * lam * (δ / 8) ≤ C * (δ / 2) := by
      have : 0 < C * δ := mul_pos hC hδ
      nlinarith
    linarith
  · -- Odd case: `Ω(Ones ∩ OddS) ≥ δ / 2`.
    have hsplit : Ω.prob Ones = Ω.prob (Ones ∩ EvenS) + Ω.prob (Ones ∩ OddS) := by
      have hdisj : Disjoint (Ones ∩ EvenS) (Ones ∩ OddS) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Nat.not_even_iff_odd.2 (Finset.mem_filter.1 (Finset.mem_inter.1 h2).2).2)
          (Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2
      rw [DistFamily.prob_eq_sum, DistFamily.prob_eq_sum, DistFamily.prob_eq_sum,
        ← Finset.sum_union hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_inter, EvenS, OddS, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases Nat.even_or_odd (weight x) with h | h <;> tauto
    have hodd : δ / 2 ≤ Ω.prob (Ones ∩ OddS) := by linarith
    -- Pick a coordinate `i` with `Inf_i[h] ≤ δ / 8`.
    have hex_i : ∃ i : Fin (2 * n), influence (Ω.weight (2 * n)) (boolReal h) i ≤ δ / 8 := by
      by_contra hall
      push Not at hall
      have hlt : (δ / 8) * ((2 * n : ℕ) : ℝ) < totalInfluence (Ω.weight (2 * n)) (boolReal h) := by
        have hne : (Finset.univ : Finset (Fin (2 * n))).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hsum := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hall i)
        simpa [totalInfluence_eq_sum, mul_comm] using hsum
      linarith
    obtain ⟨i, hi⟩ := hex_i
    let V : Finset (Fin (2 * n) → Bool) := Finset.univ.filter fun x =>
      α * ((2 * n : ℕ) : ℝ) ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ β * ((2 * n : ℕ) : ℝ)
    let Piv : Finset (Fin (2 * n) → Bool) := Finset.univ.filter fun x => h x ≠ h (flipBit x i)
    have hV_compl : Ω.prob (Finset.univ \ V) ≤ δ / 4 := by
      rw [Ω.prob_compl (by omega) V]
      have h1 := (hP.2.2.2.2.2.2 (2 * n) hN).1
      have h2 : min (δ / 4) (1 / 4) ≤ δ / 4 := min_le_left _ _
      linarith
    have hPiv_le : Ω.prob Piv ≤ δ / 8 := by rwa [← influence_boolReal_eq_prob]
    let Good := (V ∩ Ones ∩ OddS) \ Piv
    have hGood_lb : δ / 8 ≤ Ω.prob Good := by
      have h1 : Ω.prob (Ones ∩ OddS) ≤ Ω.prob (V ∩ Ones ∩ OddS) + Ω.prob (Finset.univ \ V) := by
        have hsub : Ones ∩ OddS ⊆ (V ∩ Ones ∩ OddS) ∪ (Finset.univ \ V) := fun x hx => by
          by_cases hv : x ∈ V <;> simp_all
        exact (Ω.prob_mono hsub).trans (Ω.prob_union_le _ _)
      have h2 : Ω.prob (V ∩ Ones ∩ OddS) ≤ Ω.prob Good + Ω.prob Piv := by
        have hsub : V ∩ Ones ∩ OddS ⊆ Good ∪ Piv := fun x hx => by
          by_cases hp : x ∈ Piv
          · exact Finset.mem_union_right _ hp
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx, hp⟩)
        exact (Ω.prob_mono hsub).trans (Ω.prob_union_le _ _)
      linarith
    -- Flipping bit `i` maps `Good` injectively into `Ones ∩ EvenS` with weight factor `≥ lam`.
    have heven_lb : lam * (δ / 8) ≤ Ω.prob (Ones ∩ EvenS) := by
      have hinj : Set.InjOn (fun x : Fin (2 * n) → Bool => flipBit x i) Good := by
        intro x₁ _ x₂ _ heq
        have := congrArg (fun z => flipBit z i) heq
        simpa [flipBit_flipBit] using this
      have himg_sub : Good.image (fun x => flipBit x i) ⊆ Ones ∩ EvenS := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
        have h1 := (Finset.mem_sdiff.1 hx).1
        have hnotp := (Finset.mem_sdiff.1 hx).2
        have hones : h x = true :=
          (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_inter.1 h1).1).2).2
        have hodd_x : Odd (weight x) := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2
        have hsame : h x = h (flipBit x i) := by
          by_contra hne; exact hnotp (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
        refine Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hsame.symm.trans hones⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        rcases hodd_x with ⟨k, hk⟩
        rcases weight_flipBit x i with ⟨_, hwf⟩ | ⟨_, hwf⟩
        · exact ⟨k + 1, by omega⟩
        · exact ⟨k, by omega⟩
      calc lam * (δ / 8) ≤ lam * Ω.prob Good := mul_le_mul_of_nonneg_left hGood_lb hlam0.le
        _ = ∑ x ∈ Good, lam * Ω.weight (2 * n) x := by rw [DistFamily.prob_eq_sum, Finset.mul_sum]
        _ ≤ ∑ x ∈ Good, Ω.weight (2 * n) (flipBit x i) := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hxv := (Finset.mem_filter.1
              (Finset.mem_inter.1 (Finset.mem_inter.1 (Finset.mem_sdiff.1 hx).1).1).1).2
            have hwf : weight (flipBit x i) = weight x + 1 ∨
                weight (flipBit x i) + 1 = weight x := by
              rcases weight_flipBit x i with ⟨_, h⟩ | ⟨_, h⟩
              · exact Or.inl h
              · exact Or.inr h
            exact ((hP.2.2.2.2.2.2 (2 * n) hN).2.2.1 x (flipBit x i) hxv.1 hxv.2 hwf).1.le
        _ = Ω.prob (Good.image fun x => flipBit x i) := (Finset.sum_image hinj).symm
        _ ≤ Ω.prob (Ones ∩ EvenS) := Ω.prob_mono himg_sub
    have hpb := hPB_ge (Ones ∩ EvenS) le_rfl
    have : C * lam * (δ / 8) = C * (lam * (δ / 8)) := by ring
    rw [this]
    exact (mul_le_mul_of_nonneg_left heven_lb hC.le).trans hpb

/-! ### Two-step decomposition of uniform 2-to-1 maps and Influence Preservation Lemma -/

/-- Reverse Markov inequality for `[0, 1]`-valued functions on a nonempty finset:
if `E[X] ≥ μ`, then `Pr[X ≥ μ / 2] ≥ μ / 2`. -/
private theorem finset_prob_ge_half_of_avg {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (X : α → ℝ) (hX1 : ∀ a ∈ S, X a ≤ 1) {μ : ℝ} (hμ : 0 ≤ μ)
    (havg : μ ≤ (S.card : ℝ)⁻¹ * ∑ a ∈ S, X a) :
    μ / 2 ≤ ((S.filter fun a => μ / 2 ≤ X a).card : ℝ) / (S.card : ℝ) := by
  classical
  let G := S.filter fun a => μ / 2 ≤ X a
  let B := S.filter fun a => ¬ (μ / 2 ≤ X a)
  have hScard : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have hsum_le : ∑ a ∈ S, X a ≤ (G.card : ℝ) + (S.card : ℝ) * (μ / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun a => μ / 2 ≤ X a)]
    have h1 : ∑ a ∈ G, X a ≤ (G.card : ℝ) := by
      refine (Finset.sum_le_sum fun a ha => hX1 a (Finset.mem_filter.1 ha).1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ a ∈ B, X a ≤ (S.card : ℝ) * (μ / 2) := by
      refine (Finset.sum_le_sum fun a ha => le_of_not_ge (Finset.mem_filter.1 ha).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (B.card : ℝ) ≤ S.card :=
        (Nat.cast_le (α := ℝ)).2 (Finset.card_filter_le S fun a => ¬ (μ / 2 ≤ X a))
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    linarith
  have hmul : μ * (S.card : ℝ) ≤ ∑ a ∈ S, X a := by
    have := mul_le_mul_of_nonneg_left havg hScard.le
    rwa [← mul_assoc, mul_inv_cancel₀ hScard.ne', one_mul, mul_comm] at this
  rw [le_div_iff₀ hScard]; nlinarith

/-- Symmetric distributions preserve coordinate influence under input permutations. -/
private theorem influence_comp_perm {Ω : DistFamily} (hsym : Ω.IsSymmetric) {n : ℕ}
    (f : (Fin n → Bool) → Bool) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    influence (Ω.weight n) (boolReal (minor f σ)) (σ i) =
      influence (Ω.weight n) (boolReal f) i := by
  classical
  simp only [influence_boolReal_eq_prob, DistFamily.prob_eq_sum]
  refine Finset.sum_bij (fun x _ => fun j => x (σ j)) ?_ ?_ ?_ ?_
  · intro x hx
    have hne := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have h2 : minor f σ (flipBit x (σ i)) = f (flipBit (fun j => x (σ j)) i) := by
      simp only [minor]
      congr 1; funext j
      by_cases hj : j = i
      · subst hj; simp
      · have hne' : σ j ≠ σ i := fun h => hj (σ.injective h)
        simp [hj, hne']
    rw [h2] at hne
    exact hne
  · intro x₁ _ x₂ _ heq
    funext k
    have := congrFun heq (σ.symm k)
    simpa using this
  · intro y hy
    have hne := (Finset.mem_filter.1 hy).2
    refine ⟨fun k => y (σ.symm k), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have h1 : minor f σ (fun k => y (σ.symm k)) = f y := by
        simp only [minor]; congr 1; funext j; simp
      have h2 : minor f σ (flipBit (fun k => y (σ.symm k)) (σ i)) = f (flipBit y i) := by
        simp only [minor]; congr 1; funext j
        by_cases hj : j = i
        · subst hj; simp
        · have hne' : σ j ≠ σ i := fun h => hj (σ.injective h)
          simp [hj, hne']
      rw [h1, h2]; exact hne
    · funext j; simp
  · intro x _
    refine hsym x (fun j => x (σ j)) ?_
    simp only [weight]
    refine Finset.card_bij (fun k _ => σ.symm k)
      (fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.1 hk).2⟩)
      (fun _ _ _ _ h => σ.symm.injective h)
      (fun j hj => ⟨σ j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hj).2⟩, σ.symm_apply_apply j⟩)

private theorem totalInfluence_comp_perm {Ω : DistFamily} (hsym : Ω.IsSymmetric) {n : ℕ}
    (f : (Fin n → Bool) → Bool) (σ : Equiv.Perm (Fin n)) :
    totalInfluence (Ω.weight n) (boolReal (minor f σ)) =
      totalInfluence (Ω.weight n) (boolReal f) := by
  simp only [totalInfluence_eq_sum]
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ => influence_comp_perm hsym f σ i

/-- Order-preserving equivalence between `Fin (2 * m)` and `Fin (2 * m + 2) \ {j, last}`. -/
private def remEquiv {m : ℕ} (j : Fin (2 * m + 1)) :
    Fin (2 * m) ≃ {a : Fin (2 * m + 2) // a ≠ j.castSucc ∧ a ≠ Fin.last (2 * m + 1)} where
  toFun r := ⟨(j.succAbove r).castSucc,
    ⟨fun h => j.succAbove_ne r (Fin.castSucc_injective _ h), Fin.castSucc_ne_last _⟩⟩
  invFun a :=
    if hlt : a.1.1 < j.1 then ⟨a.1.1, by omega⟩
    else ⟨a.1.1 - 1, by
      have h1 := a.1.2
      have h2 : a.1.1 ≠ 2 * m + 1 := fun h => a.2.2 (Fin.ext h)
      have h3 : a.1.1 ≠ j.1 := fun h => a.2.1 (Fin.ext h)
      omega⟩
  left_inv r := by
    apply Fin.ext
    dsimp only
    by_cases h : r.castSucc < j
    · simp only [Fin.succAbove_of_castSucc_lt j r h, Fin.val_castSucc]
      have hlt : r.1 < j.1 := h
      simp [hlt]
    · simp only [Fin.succAbove_of_le_castSucc j r (le_of_not_gt h), Fin.val_castSucc, Fin.val_succ]
      have hge : j.1 ≤ r.1 := le_of_not_gt h
      have hnot : ¬ r.1 + 1 < j.1 := by omega
      simp [hnot]
  right_inv a := by
    rcases a with ⟨a, hne_j, hne_last⟩
    apply Subtype.ext
    apply Fin.ext
    dsimp only
    have h1 : a.1 ≠ j.1 := fun h => hne_j (Fin.ext h)
    have h2 : a.1 ≠ 2 * m + 1 := fun h => hne_last (Fin.ext h)
    split_ifs with hlt
    · have hc : (⟨a.1, by omega⟩ : Fin (2 * m)).castSucc < j := hlt
      rw [Fin.succAbove_of_castSucc_lt j _ hc]
      rfl
    · have hc : j ≤ (⟨a.1 - 1, by omega⟩ : Fin (2 * m)).castSucc := by
        change j.1 ≤ a.1 - 1; omega
      rw [Fin.succAbove_of_le_castSucc j _ hc]
      change (a.1 - 1) + 1 = a.1; omega

/-- Compose a pairing choice `j`, output slot `k`, and inner 2-to-1 map `π'` into a 2-to-1 map
on `Fin (2 * (m + 1)) → Fin (m + 1)`. -/
private def composeTwoToOne {m : ℕ} (j : Fin (2 * m + 1)) (k : Fin (m + 1))
    (π' : Fin (2 * m) → Fin m) : Fin (2 * (m + 1)) → Fin (m + 1) :=
  fun a =>
    if ha1 : a = j.castSucc then k
    else if ha2 : a = Fin.last (2 * m + 1) then k
    else k.succAbove (π' ((remEquiv j).symm ⟨a, ha1, ha2⟩))

/-- Two-step decomposition `twoToOneMaps (m + 1) ≃ Fin (2m + 1) × Fin (m + 1) × twoToOneMaps m`. -/
private theorem sum_twoToOneMaps_succ {m : ℕ} (F : (Fin (2 * (m + 1)) → Fin (m + 1)) → ℝ) :
    ∑ π ∈ twoToOneMaps (m + 1), F π =
      ∑ j : Fin (2 * m + 1), ∑ k : Fin (m + 1), ∑ π' ∈ twoToOneMaps m,
        F (composeTwoToOne j k π') := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => composeTwoToOne p.1.1 p.1.2 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨⟨j, k⟩, π'⟩ hp
    have hπ' : IsTwoToOne π' := mem_twoToOneMaps_iff.1 (Finset.mem_product.1 hp).2
    refine mem_twoToOneMaps_iff.2 fun r => ?_
    by_cases hr : r = k
    · subst hr
      have hfib : (Finset.univ.filter fun a : Fin (2 * (m + 1)) =>
          composeTwoToOne j r π' a = r) = {j.castSucc, Fin.last (2 * m + 1)} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h1 : a = j.castSucc
        · simp [composeTwoToOne, h1]
        · by_cases h2 : a = Fin.last (2 * m + 1)
          · simp [composeTwoToOne, h2]
          · simp [composeTwoToOne, h1, h2, Fin.succAbove_ne]
      rw [hfib, Finset.card_pair (Fin.castSucc_ne_last j)]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hr
      have hbij : (Finset.univ.filter fun a : Fin (2 * (m + 1)) =>
          composeTwoToOne j k π' a = k.succAbove s).card =
          (Finset.univ.filter fun t : Fin (2 * m) => π' t = s).card := by
        refine Finset.card_bij
          (fun a ha => (remEquiv j).symm ⟨a,
            fun h => by have := (Finset.mem_filter.1 ha).2; simp [composeTwoToOne, h] at this,
            fun h => by have := (Finset.mem_filter.1 ha).2; simp [composeTwoToOne, h] at this⟩)
          (fun a ha => by
            have hv := (Finset.mem_filter.1 ha).2
            have h1 : a ≠ j.castSucc := fun h => by simp [composeTwoToOne, h] at hv
            have h2 : a ≠ Fin.last (2 * m + 1) := fun h => by simp [composeTwoToOne, h] at hv
            simp only [composeTwoToOne, h1, h2, ↓reduceDIte] at hv
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.succAbove_right_injective hv⟩)
          (fun _ _ _ _ heq => congrArg Subtype.val ((remEquiv j).symm.injective heq))
          (fun t ht => by
            have ha1 := (remEquiv j t).2.1; have ha2 := (remEquiv j t).2.2
            refine ⟨(remEquiv j t).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              (remEquiv j).symm_apply_apply t⟩
            simp only [composeTwoToOne, ha1, ha2, ↓reduceDIte,
              (remEquiv j).symm_apply_apply t, (Finset.mem_filter.1 ht).2])
      exact hbij.trans (hπ' s)
  · rintro ⟨⟨j₁, k₁⟩, π₁⟩ _ ⟨⟨j₂, k₂⟩, π₂⟩ _ heq
    have hk : k₁ = k₂ := by
      have := congrFun heq (Fin.last (2 * m + 1))
      simpa [composeTwoToOne, (Fin.castSucc_ne_last _).symm] using this
    subst hk
    have hj : j₁ = j₂ := by
      have h := congrFun heq j₁.castSucc
      simp only [composeTwoToOne, ↓reduceDIte] at h
      by_contra hne
      have h1 : j₁.castSucc ≠ j₂.castSucc := fun hc => hne (Fin.castSucc_injective _ hc)
      simp only [h1, Fin.castSucc_ne_last j₁, ↓reduceDIte] at h
      exact Fin.succAbove_ne k₁ _ h.symm
    subst hj
    have hπ : π₁ = π₂ := by
      funext t
      have h := congrFun heq (remEquiv j₁ t).1
      simp only [composeTwoToOne, (remEquiv j₁ t).2.1, (remEquiv j₁ t).2.2, ↓reduceDIte,
        (remEquiv j₁).symm_apply_apply t] at h
      exact Fin.succAbove_right_injective h
    subst hπ; rfl
  · intro π hπ
    have h21 : IsTwoToOne π := mem_twoToOneMaps_iff.1 hπ
    let k := π (Fin.last (2 * m + 1))
    let fib := (Finset.univ.filter fun a : Fin (2 * (m + 1)) => π a = k).erase
      (Fin.last (2 * m + 1))
    have hfib_card : fib.card = 1 := by
      dsimp only [fib]
      have hmem : Fin.last (2 * m + 1) ∈
          Finset.univ.filter (fun a : Fin (2 * (m + 1)) => π a = k) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem hmem, h21 k]
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.1 hfib_card
    have hj₀_mem : j₀ ∈ fib := by rw [hj₀]; exact Finset.mem_singleton_self j₀
    have hj₀_ne : j₀ ≠ Fin.last (2 * m + 1) := Finset.ne_of_mem_erase hj₀_mem
    have hj₀_eq : π j₀ = k := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj₀_mem)).2
    let j : Fin (2 * m + 1) := ⟨j₀.1, by
      have := j₀.2; have : j₀.1 ≠ 2 * m + 1 := fun h => hj₀_ne (Fin.ext h); omega⟩
    have hj_cast : j.castSucc = j₀ := Fin.ext rfl
    have hother (a : Fin (2 * (m + 1))) (h1 : a ≠ j.castSucc) (h2 : a ≠ Fin.last (2 * m + 1)) :
        π a ≠ k := by
      intro hak
      have hmem : a ∈ fib := Finset.mem_erase.2 ⟨h2, Finset.mem_filter.2 ⟨Finset.mem_univ _, hak⟩⟩
      rw [hj₀, Finset.mem_singleton] at hmem
      exact h1 (hmem.trans hj_cast.symm)
    let π' : Fin (2 * m) → Fin m := fun t =>
      Classical.choose (Fin.exists_succAbove_eq
        (hother (remEquiv j t).1 (remEquiv j t).2.1 (remEquiv j t).2.2))
    have hπ'_spec (t : Fin (2 * m)) : k.succAbove (π' t) = π (remEquiv j t).1 :=
      Classical.choose_spec (Fin.exists_succAbove_eq
        (hother (remEquiv j t).1 (remEquiv j t).2.1 (remEquiv j t).2.2))
    have hπ'_21 : IsTwoToOne π' := by
      intro s
      have hbij : (Finset.univ.filter fun t : Fin (2 * m) => π' t = s).card =
          (Finset.univ.filter fun a : Fin (2 * (m + 1)) => π a = k.succAbove s).card := by
        refine Finset.card_bij (fun t _ => (remEquiv j t).1) ?_ ?_ ?_
        · intro t ht
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [← hπ'_spec t, (Finset.mem_filter.1 ht).2]
        · intro t₁ _ t₂ _ heq
          exact (remEquiv j).injective (Subtype.ext heq)
        · intro a ha
          have hva := (Finset.mem_filter.1 ha).2
          have hne_k : π a ≠ k := by rw [hva]; exact Fin.succAbove_ne k s
          have h1 : a ≠ j.castSucc := fun h => hne_k (by rw [h, hj_cast, hj₀_eq])
          have h2 : a ≠ Fin.last (2 * m + 1) := fun h => hne_k (by rw [h])
          let t := (remEquiv j).symm ⟨a, h1, h2⟩
          refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            congrArg Subtype.val ((remEquiv j).apply_symm_apply ⟨a, h1, h2⟩)⟩
          apply Fin.succAbove_right_injective (p := k)
          rw [hπ'_spec t, congrArg Subtype.val ((remEquiv j).apply_symm_apply ⟨a, h1, h2⟩), hva]
      exact hbij.trans (h21 (k.succAbove s))
    refine ⟨((j, k), π'), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_univ _⟩, mem_twoToOneMaps_iff.2 hπ'_21⟩, ?_⟩
    funext a
    simp only [composeTwoToOne]
    by_cases h1 : a = j.castSucc
    · simp [h1, hj_cast, hj₀_eq]
    · by_cases h2 : a = Fin.last (2 * m + 1)
      · simp [h2, k]
      · simp only [h1, h2, ↓reduceDIte]
        rw [hπ'_spec]
        exact congrArg π (congrArg Subtype.val ((remEquiv j).apply_symm_apply ⟨a, h1, h2⟩))
  · intro _ _; rfl

/-- Card identity for `twoToOneMaps (m + 1)`. -/
private theorem card_twoToOneMaps_succ (m : ℕ) :
    (twoToOneMaps (m + 1)).card = (2 * m + 1) * (m + 1) * (twoToOneMaps m).card := by
  have h := sum_twoToOneMaps_succ (m := m) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  have h' : ((twoToOneMaps (m + 1)).card : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * ((twoToOneMaps m).card : ℝ)) := by
    simpa [mul_assoc] using h
  have hnat : (twoToOneMaps (m + 1)).card = (2 * m + 1) * ((m + 1) * (twoToOneMaps m).card) := by
    exact_mod_cast h'
  linarith

/-- Permutation of `Fin (2 * m + 2)` placing `j` at `2m` and keeping `last` at `2m + 1`. -/
private def moveToPenultimate {m : ℕ} (j : Fin (2 * m + 1)) : Equiv.Perm (Fin (2 * (m + 1))) where
  toFun a :=
    if h1 : a = Fin.last (2 * m + 1) then Fin.last (2 * m + 1)
    else if h2 : a = j.castSucc then Fin.castSucc (Fin.last (2 * m))
    else ((remEquiv j).symm ⟨a, h2, h1⟩).castSucc.castSucc
  invFun b :=
    Fin.lastCases (Fin.last (2 * m + 1))
      (Fin.lastCases j.castSucc (fun r => (remEquiv j r).1)) b
  left_inv a := by
    by_cases h1 : a = Fin.last (2 * m + 1)
    · simp [h1]
    · by_cases h2 : a = j.castSucc
      · simp [h2]
      · simp only [h1, h2, ↓reduceDIte, Fin.lastCases_castSucc]
        exact congrArg Subtype.val ((remEquiv j).apply_symm_apply ⟨a, h2, h1⟩)
  right_inv b := by
    refine Fin.lastCases ?_ (fun c => Fin.lastCases ?_ (fun r => ?_) c) b
    · simp
    · simp [Fin.castSucc_ne_last j]
    · simp only [Fin.lastCases_castSucc]
      have ha1 := (remEquiv j r).2.1
      have ha2 := (remEquiv j r).2.2
      simp only [ha2, ha1, ↓reduceDIte]
      have hsymm : (remEquiv j).symm ⟨(remEquiv j r).1, ha1, ha2⟩ = r :=
        (remEquiv j).symm_apply_apply r
      rw [hsymm]

/-- Lift a 2-to-1 map `π' : Fin (2m) → Fin m` to `Fin (2m + 1) → Fin (m + 1)` fixing `last`. -/
private def liftTwoToOne {m : ℕ} (π' : Fin (2 * m) → Fin m) : Fin (2 * m + 1) → Fin (m + 1) :=
  Fin.snoc (fun r => (π' r).castSucc) (Fin.last m)

/-- Permutation placing `Fin.last (2m + 1)` at `2m` and `j.castSucc` at `2m + 1`. -/
private def moveLastAndJ {m : ℕ} (j : Fin (2 * m + 1)) : Equiv.Perm (Fin (2 * (m + 1))) :=
  Equiv.swap (Fin.castSucc (Fin.last (2 * m))) (Fin.last (2 * m + 1)) * moveToPenultimate j

/-- Output-slot permutation sending `Fin.last m ↦ k` and `s.castSucc ↦ k.succAbove s`. -/
private noncomputable def outPerm {m : ℕ} (k : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases k k.succAbove
  invFun r :=
    if hr : r = k then Fin.last m
    else (Classical.choose (Fin.exists_succAbove_eq hr)).castSucc
  left_inv r := by
    refine Fin.lastCases ?_ (fun s => ?_) r
    · simp
    · simp only [Fin.lastCases_castSucc, Fin.succAbove_ne k s, ↓reduceDIte]
      congr 1
      exact Fin.succAbove_right_injective
        (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne k s)))
  right_inv r := by
    by_cases hr : r = k
    · simp [hr]
    · simp only [hr, ↓reduceDIte, Fin.lastCases_castSucc]
      exact Classical.choose_spec (Fin.exists_succAbove_eq hr)

/-- Key algebraic factorization of `composeTwoToOne j k π'`. -/
private theorem minor_composeTwoToOne_eq {m : ℕ} (f : (Fin (2 * (m + 1)) → Bool) → Bool)
    (j : Fin (2 * m + 1)) (k : Fin (m + 1)) (π' : Fin (2 * m) → Fin m) :
    minor f (composeTwoToOne j k π') =
      minor (minor (minor (minor f (moveLastAndJ j)) (pairLastMap (2 * m)))
        (liftTwoToOne π')) (outPerm k) := by
  funext y
  simp only [minor]
  congr 1
  funext a
  congr 1
  simp only [composeTwoToOne, moveLastAndJ, Equiv.Perm.mul_apply, moveToPenultimate,
    Equiv.coe_fn_mk]
  by_cases h1 : a = Fin.last (2 * m + 1)
  · subst h1
    simp [(Fin.castSucc_ne_last j).symm, pairLastMap, liftTwoToOne, outPerm]
  · by_cases h2 : a = j.castSucc
    · subst h2
      simp [Fin.castSucc_ne_last j, pairLastMap, liftTwoToOne, outPerm]
    · simp only [h1, h2, ↓reduceDIte]
      set r := (remEquiv j).symm ⟨a, h2, h1⟩
      have hne_pen : r.castSucc.castSucc ≠ Fin.castSucc (Fin.last (2 * m)) := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hne_last : r.castSucc.castSucc ≠ Fin.last (2 * m + 1) := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne_pen hne_last]
      simp [pairLastMap, liftTwoToOne, outPerm]

/-- **Uniform Influence Preservation Lemma** (uniform version of Lemma 3.2, covering
Theorem 3.4 over `p ∈ (λ, 1 - λ)` as well as Lemma 3.2 and Theorem 3.6). -/
theorem uniform_influence_preservation_lemma {ι : Type*} {S : Set ι} {Ω : ι → DistFamily}
    (hU : IsUniformlyReasonable S Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (γ τ : ℝ), 0 < γ ∧ 0 < τ ∧
      ∀ a ∈ S, ∀ (n : ℕ), N ≤ 2 * n → ∀ (f : (Fin (2 * n) → Bool) → Bool),
        totalInfluence ((Ω a).weight (2 * n)) (boolReal f) ≤ γ * ((2 * n : ℕ) : ℝ) →
        ∀ i : Fin (2 * n), δ ≤ influence ((Ω a).weight (2 * n)) (boolReal f) i →
          τ ≤ (((twoToOneMaps n).filter fun π =>
            τ ≤ influence ((Ω a).weight n) (boolReal (minor f π)) (π i)).card : ℝ) /
            ((twoToOneMaps n).card : ℝ) := by
  classical
  obtain ⟨hsym, ⟨C, hC, hPB⟩, hparams⟩ := hU
  by_cases hSne : S.Nonempty
  swap
  · refine ⟨2, 1, 1 / 2, one_pos, by norm_num, fun a ha => False.elim (hSne ⟨a, ha⟩)⟩
  obtain ⟨a₀, ha₀⟩ := hSne
  obtain ⟨α₀, β₀, lam₀, N₀, hP0⟩ := hparams (min (δ / 16) (1 / 4)) (by positivity)
  have hlam0 : 0 < lam₀ := (hP0 a₀ ha₀).2.2.2.1
  obtain ⟨α₁, β₁, lam₁, N₁, hP1⟩ := hparams (min (lam₀ ^ 3 * δ / 16) (1 / 4)) (by positivity)
  have hlam1 : 0 < lam₁ := (hP1 a₀ ha₀).2.2.2.1
  let δ₀ : ℝ := lam₀ ^ 3 * δ / 8; have hδ0 : 0 < δ₀ := by positivity
  obtain ⟨α₂, β₂, lam₂, N₂, hP2⟩ := hparams (min (δ₀ / 4) (1 / 4)) (by positivity)
  have hlam2 : 0 < lam₂ := (hP2 a₀ ha₀).2.2.2.1
  let δ₁ : ℝ := lam₂ ^ 2 / 2 * (δ₀ / 4); have hδ1 : 0 < δ₁ := by positivity
  obtain ⟨α₃, β₃, lam₃, N₃, hP3⟩ := hparams (min (δ₁ / 4) (1 / 4)) (by positivity)
  have hlam3 : 0 < lam₃ := (hP3 a₀ ha₀).2.2.2.1
  let β_pb : ℝ := C * lam₃ * (δ₁ / 8); have hβpb : 0 < β_pb := by positivity
  let ζ : ℝ := δ₁ / 8; have hζ : 0 < ζ := by positivity
  obtain ⟨α₄, β₄, lam₄, N₄, hP4⟩ := hparams (min (ζ / 4) (1 / 4)) (by positivity)
  have hlam4 : 0 < lam₄ := (hP4 a₀ ha₀).2.2.2.1
  obtain ⟨α₅, β₅, lam₅, N₅, hP5⟩ := hparams (min (ζ * lam₄ ^ 2 / 16) (1 / 4)) (by positivity)
  have hlam5 : 0 < lam₅ := (hP5 a₀ ha₀).2.2.2.1
  obtain ⟨α₆, β₆, lam₆, N₆, hP6⟩ := hparams (min (β_pb / 2) (1 / 4)) (by positivity)
  have hlam6 : 0 < lam₆ := (hP6 a₀ ha₀).2.2.2.1
  let β_fin : ℝ := lam₆ ^ 2 * (β_pb / 2); have hβfin : 0 < β_fin := by positivity
  let γ : ℝ := min (lam₀ ^ 3 * lam₁ ^ 2 * δ / 16) (ζ * lam₄ ^ 2 * lam₅ ^ 2 / 32)
  have hγ : 0 < γ := by positivity
  let τ : ℝ := min (β_fin / 2) ((δ₀ / 2) * (β_fin / 2)); have hτ : 0 < τ := by positivity
  let N_big : ℕ := Nat.ceil ((8 : ℝ) / (ζ * lam₄ ^ 2))
  let N : ℕ := max (max (max N₀ N₁) (max N₂ N₃)) (max (max N₄ N₅) (max N₆ N_big)) * 2 + 4
  refine ⟨N, γ, τ, hγ, hτ, fun a ha n hn f hI i hi => ?_⟩
  have hn_ge2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_pos : 0 < m := by omega
  -- WLOG `i = Fin.last (2 * m + 1)`.
  let σ_i : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap i (Fin.last (2 * m + 1))
  let f₀ : (Fin (2 * (m + 1)) → Bool) → Bool := minor f σ_i
  have hf0_I : totalInfluence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) ≤
      γ * ((2 * (m + 1) : ℕ) : ℝ) := by
    rwa [totalInfluence_comp_perm (hsym a ha) f σ_i]
  have hf0_inf :
      δ ≤ influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) (Fin.last (2 * m + 1)) := by
    have h1 := influence_comp_perm (hsym a ha) f σ_i i
    simp only [σ_i, Equiv.swap_apply_left] at h1; rwa [h1]
  have hcomp_21 (π : Fin (2 * (m + 1)) → Fin (m + 1)) (hπ : π ∈ twoToOneMaps (m + 1)) :
      π ∘ σ_i ∈ twoToOneMaps (m + 1) := mem_twoToOneMaps_iff.2 fun r => by
    have hbij : (Finset.univ.filter fun x => π (σ_i x) = r).card =
        (Finset.univ.filter fun x => π x = r).card :=
      Finset.card_bij (fun x _ => σ_i x)
        (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩)
        (fun _ _ _ _ h => σ_i.injective h)
        (fun x hx => ⟨σ_i.symm x, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.1 hx).2⟩, σ_i.apply_symm_apply x⟩)
    exact hbij.trans (mem_twoToOneMaps_iff.1 hπ r)
  have hcard_reduce :
      ((twoToOneMaps (m + 1)).filter fun π =>
        τ ≤ influence ((Ω a).weight (m + 1)) (boolReal (minor f π)) (π i)).card =
      ((twoToOneMaps (m + 1)).filter fun π =>
        τ ≤ influence ((Ω a).weight (m + 1)) (boolReal (minor f₀ π))
          (π (Fin.last (2 * m + 1)))).card := by
    refine Finset.card_bij (fun π _ => π ∘ σ_i) ?_ ?_ ?_
    · intro π hπ
      obtain ⟨hπ21, hinfπ⟩ := Finset.mem_filter.1 hπ
      refine Finset.mem_filter.2 ⟨hcomp_21 π hπ21, ?_⟩
      have hminor : minor f₀ (π ∘ σ_i) = minor f π := by
        funext y; simp [f₀, minor, σ_i, Equiv.swap_apply_self]
      have hlast : (π ∘ σ_i) (Fin.last (2 * m + 1)) = π i := by
        simp [σ_i, Equiv.swap_apply_right]
      rwa [hminor, hlast]
    · intro π₁ _ π₂ _ heq
      funext x; simpa using congrFun heq (σ_i.symm x)
    · intro π hπ
      obtain ⟨hπ21, hinfπ⟩ := Finset.mem_filter.1 hπ
      refine ⟨π ∘ σ_i, Finset.mem_filter.2 ⟨hcomp_21 π hπ21, ?_⟩,
        funext fun x => by simp [σ_i, Equiv.swap_apply_self]⟩
      have hlast : (π ∘ σ_i) i = π (Fin.last (2 * m + 1)) := by
        simp [σ_i, Equiv.swap_apply_left]
      rwa [hlast]
  rw [hcard_reduce]
  -- Define Step-I paired functions `gJ j` for each partner `j : Fin (2 * m + 1)`.
  let fJ (j : Fin (2 * m + 1)) : (Fin (2 * m + 2) → Bool) → Bool := minor f₀ (moveLastAndJ j)
  let gJ (j : Fin (2 * m + 1)) : (Fin (2 * m + 1) → Bool) → Bool :=
    minor (fJ j) (pairLastMap (2 * m))
  -- Step I: Average `Inf_{2m}(gJ j)` over `j` via Lemma A.3.
  have hStepI_each (j : Fin (2 * m + 1)) :
      lam₀ ^ 3 / 4 * δ -
          (lam₁ ^ 2)⁻¹ * influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) j.castSucc ≤
        influence ((Ω a).weight (2 * m + 1)) (boolReal (gJ j)) (Fin.last (2 * m)) := by
    have hinf_pen : δ ≤ influence ((Ω a).weight (2 * m + 2)) (boolReal (fJ j))
        (Fin.castSucc (Fin.last (2 * m))) := by
      have h1 := influence_comp_perm (hsym a ha) f₀ (moveLastAndJ j) (Fin.last (2 * m + 1))
      have heq : moveLastAndJ j (Fin.last (2 * m + 1)) = Fin.castSucc (Fin.last (2 * m)) := by
        simp [moveLastAndJ, moveToPenultimate]
      rw [heq] at h1
      change δ ≤ influence ((Ω a).weight (2 * (m + 1))) (boolReal (minor f₀ (moveLastAndJ j)))
        (Fin.castSucc (Fin.last (2 * m)))
      rw [h1]
      exact hf0_inf
    have hinf_last : influence ((Ω a).weight (2 * m + 2)) (boolReal (fJ j)) (Fin.last (2 * m + 1)) =
        influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) j.castSucc := by
      have h1 := influence_comp_perm (hsym a ha) f₀ (moveLastAndJ j) j.castSucc
      have heq : moveLastAndJ j j.castSucc = Fin.last (2 * m + 1) := by
        simp [moveLastAndJ, moveToPenultimate, Fin.castSucc_ne_last j]
      rw [heq] at h1
      exact h1
    rw [← hinf_last]
    exact influence_first_step hδ (hP0 a ha) (hP1 a ha) (by omega) (fJ j) hinf_pen
  have hStepI_avg : δ₀ ≤ ((2 * m + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j : Fin (2 * m + 1),
        influence ((Ω a).weight (2 * m + 1)) (boolReal (gJ j)) (Fin.last (2 * m)) := by
    have hsum_le : ∑ j : Fin (2 * m + 1),
          influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) j.castSucc ≤
        totalInfluence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) := by
      have hsplit : totalInfluence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) =
          (∑ j : Fin (2 * m + 1),
            influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) j.castSucc) +
          influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) (Fin.last (2 * m + 1)) := by
        change ∑ i : Fin ((2 * m + 1) + 1),
            influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) i = _
        exact Fin.sum_univ_castSucc _
      rw [hsplit]
      have hnn := (Ω a).influence_boolReal_nonneg f₀ (Fin.last (2 * m + 1))
      linarith only [hnn]
    have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
    have hsum_lb : ((2 * m + 1 : ℕ) : ℝ) * (lam₀ ^ 3 / 4 * δ) -
        (lam₁ ^ 2)⁻¹ * (γ * ((2 * (m + 1) : ℕ) : ℝ)) ≤
        ∑ j : Fin (2 * m + 1),
          influence ((Ω a).weight (2 * m + 1)) (boolReal (gJ j)) (Fin.last (2 * m)) := by
      calc ((2 * m + 1 : ℕ) : ℝ) * (lam₀ ^ 3 / 4 * δ) -
              (lam₁ ^ 2)⁻¹ * (γ * ((2 * (m + 1) : ℕ) : ℝ))
          ≤ ((2 * m + 1 : ℕ) : ℝ) * (lam₀ ^ 3 / 4 * δ) -
              (lam₁ ^ 2)⁻¹ * totalInfluence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) := by gcongr
        _ ≤ ((2 * m + 1 : ℕ) : ℝ) * (lam₀ ^ 3 / 4 * δ) -
              (lam₁ ^ 2)⁻¹ * ∑ j : Fin (2 * m + 1),
                influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) j.castSucc := by gcongr
        _ = ∑ j : Fin (2 * m + 1), (lam₀ ^ 3 / 4 * δ -
              (lam₁ ^ 2)⁻¹ * influence ((Ω a).weight (2 * (m + 1))) (boolReal f₀) j.castSucc) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun j _ => hStepI_each j
    have hratio : ((2 * (m + 1) : ℕ) : ℝ) ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hγ1 : γ ≤ lam₀ ^ 3 * lam₁ ^ 2 * δ / 16 := min_le_left _ _
    have hterm : (lam₁ ^ 2)⁻¹ * (γ * ((2 * (m + 1) : ℕ) : ℝ)) ≤
        ((2 * m + 1 : ℕ) : ℝ) * (lam₀ ^ 3 * δ / 8) := by
      calc (lam₁ ^ 2)⁻¹ * (γ * ((2 * (m + 1) : ℕ) : ℝ))
          ≤ (lam₁ ^ 2)⁻¹ * ((lam₀ ^ 3 * lam₁ ^ 2 * δ / 16) * (2 * ((2 * m + 1 : ℕ) : ℝ))) := by
            gcongr
        _ = ((2 * m + 1 : ℕ) : ℝ) * (lam₀ ^ 3 * δ / 8) := by field_simp; ring
    have hmul : ((2 * m + 1 : ℕ) : ℝ) * δ₀ ≤
        ∑ j : Fin (2 * m + 1),
          influence ((Ω a).weight (2 * m + 1)) (boolReal (gJ j)) (Fin.last (2 * m)) := by
      dsimp only [δ₀]; linarith
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 h2m1_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h2m1_pos.ne', one_mul] at hdiv
  let GoodJ : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun j =>
    δ₀ / 2 ≤ influence ((Ω a).weight (2 * m + 1)) (boolReal (gJ j)) (Fin.last (2 * m))
  have hGoodJ : δ₀ / 2 * ((2 * m + 1 : ℕ) : ℝ) ≤ (GoodJ.card : ℝ) := by
    have h := finset_prob_ge_half_of_avg (Finset.univ : Finset (Fin (2 * m + 1)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun j => influence ((Ω a).weight (2 * m + 1)) (boolReal (gJ j)) (Fin.last (2 * m)))
      (fun j _ => (Ω a).influence_boolReal_le_one (by omega) _ _) hδ0.le
      (by simpa [Fintype.card_fin] using hStepI_avg)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact (le_div_iff₀ (by positivity)).1 h
  -- Step II: For each `j ∈ GoodJ`, at least a `β_fin / 2` fraction of `π' ∈ twoToOneMaps m`
  -- satisfy `Inf_m(minor (gJ j) (liftTwoToOne π')) ≥ β_fin / 2`.
  have hStepII (j : Fin (2 * m + 1)) (hj : j ∈ GoodJ) :
      β_fin / 2 * ((twoToOneMaps m).card : ℝ) ≤
        (((twoToOneMaps m).filter fun π' =>
          β_fin / 2 ≤ influence ((Ω a).weight (m + 1))
            (boolReal (minor (gJ j) (liftTwoToOne π'))) (Fin.last m)).card : ℝ) := by
    have hj_inf : δ₀ / 2 ≤
        influence ((Ω a).weight (2 * m + 1)) (boolReal (gJ j)) (Fin.last (2 * m)) :=
      (Finset.mem_filter.1 hj).2
    let h_j : (Fin (2 * m) → Bool) → Bool := fun x =>
      decide (gJ j (Fin.snoc x false) ≠ gJ j (Fin.snoc x true))
    -- Relate `Inf(gJ j, last)` to `E_Ω[h_j]` via Claim A.2.
    let A_j : Finset (Fin (2 * m) → Bool) := Finset.univ.filter fun x => h_j x = true
    have hPiv_eq : (Finset.univ.filter fun z : Fin (2 * m + 1) → Bool =>
        gJ j z ≠ gJ j (flipBit z (Fin.last (2 * m)))) =
        Finset.univ.filter fun z : Fin (2 * m + 1) → Bool => Fin.init z ∈ A_j := by
      ext z
      simp only [A_j, h_j, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      have hflip : flipBit z (Fin.last (2 * m)) =
          Fin.snoc (Fin.init z) (!(z (Fin.last (2 * m)))) := by
        funext r
        refine Fin.lastCases ?_ (fun s => ?_) r
        · simp
        · simp [Fin.castSucc_ne_last s, Fin.init]
      have hself : z = Fin.snoc (Fin.init z) (z (Fin.last (2 * m))) := (Fin.snoc_init_self z).symm
      rw [hflip, show gJ j z = gJ j (Fin.snoc (Fin.init z) (z (Fin.last (2 * m)))) from
        congrArg (gJ j) hself]
      cases z (Fin.last (2 * m))
      · rfl
      · exact ne_comm
    have hEh_ge : δ₁ ≤ distExpect ((Ω a).weight (2 * m)) (boolReal h_j) := by
      have h2 := (reasonable_set_extensions (hP2 a ha) (min_le_right _ _) (by omega) A_j).2
      rw [influence_boolReal_eq_prob, hPiv_eq] at hj_inf
      rw [distExpect_boolReal_eq_prob]
      have heps2 : min (δ₀ / 4) (1 / 4) ≤ δ₀ / 4 := min_le_left _ _
      have hdiff : δ₀ / 4 ≤ (2 * (lam₂ ^ 2)⁻¹) * (Ω a).prob A_j := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ lam₂ ^ 2 / 2)
      have hcancel : lam₂ ^ 2 / 2 * ((2 * (lam₂ ^ 2)⁻¹) * (Ω a).prob A_j) = (Ω a).prob A_j := by
        field_simp
      rw [hcancel] at hmul
      exact hmul
    -- Bound `I_Ω[h_j] ≤ ζ * (2 * m)` via Lemma A.4.
    have hIh_le : totalInfluence ((Ω a).weight (2 * m)) (boolReal h_j) ≤
        ζ * ((2 * m : ℕ) : ℝ) := by
      have hfJ_I : totalInfluence ((Ω a).weight (2 * m + 2)) (boolReal (fJ j)) ≤
          (ζ * lam₄ ^ 2 * lam₅ ^ 2 / 32) * ((2 * m + 2 : ℕ) : ℝ) := by
        have h1 := totalInfluence_comp_perm (hsym a ha) f₀ (moveLastAndJ j)
        have h2 : γ ≤ ζ * lam₄ ^ 2 * lam₅ ^ 2 / 32 := min_le_right _ _
        have h3 : totalInfluence ((Ω a).weight (2 * m + 2)) (boolReal (fJ j)) ≤
            γ * ((2 * m + 2 : ℕ) : ℝ) := by
          change totalInfluence ((Ω a).weight (2 * (m + 1)))
              (boolReal (minor f₀ (moveLastAndJ j))) ≤ γ * ((2 * (m + 1) : ℕ) : ℝ)
          rw [h1]
          exact hf0_I
        exact h3.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
      have hm_big : (8 : ℝ) / (ζ * lam₄ ^ 2) ≤ ((2 * m : ℕ) : ℝ) := by
        have hceil : (8 : ℝ) / (ζ * lam₄ ^ 2) ≤ (N_big : ℝ) := Nat.le_ceil _
        have hle : N_big ≤ 2 * m := by omega
        exact hceil.trans (by exact_mod_cast hle)
      exact derivative_small_totalInfluence hζ (hP4 a ha) (hP5 a ha) (by omega) hm_big
        (fJ j) hfJ_I
    -- Apply Lemma A.5: `β_pb ≤ E_{PB^Ω}[h_j]`.
    have hPB_ge : β_pb ≤ distExpect ((pullbackDist (Ω a)).weight (2 * m)) (boolReal h_j) :=
      pullback_expect_pos hC hδ1 (hPB a ha m hm_pos) (hP3 a ha) hm_pos (by omega) h_j hEh_ge hIh_le
    rw [pullbackDist_expect (Ω a) hm_pos (boolReal h_j)] at hPB_ge
    -- Relate each `E_Ω[minor h_j π']` to `Inf(minor (gJ j) (liftTwoToOne π'), last)` via Claim A.2.
    have hlink (π' : Fin (2 * m) → Fin m) :
        distExpect ((Ω a).weight m) (minor (boolReal h_j) π') ≤
          (lam₆ ^ 2)⁻¹ * influence ((Ω a).weight (m + 1))
            (boolReal (minor (gJ j) (liftTwoToOne π'))) (Fin.last m) + β_pb / 2 := by
      have hminor_eq : minor (boolReal h_j) π' = boolReal (minor h_j π') := rfl
      rw [hminor_eq, distExpect_boolReal_eq_prob, influence_boolReal_eq_prob]
      let A' : Finset (Fin m → Bool) := Finset.univ.filter fun y => minor h_j π' y = true
      have h1 := (reasonable_set_extensions (hP6 a ha) (min_le_right _ _) (by omega) A').1
      have hPiv' : (Finset.univ.filter fun z : Fin (m + 1) → Bool => Fin.init z ∈ A') =
          Finset.univ.filter fun z : Fin (m + 1) → Bool =>
            minor (gJ j) (liftTwoToOne π') z ≠
              minor (gJ j) (liftTwoToOne π') (flipBit z (Fin.last m)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [A', h_j, minor, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]
        have hlift (b : Bool) : (fun r => Fin.snoc (Fin.init z) b (liftTwoToOne π' r)) =
            Fin.snoc (fun t => Fin.init z (π' t)) b := by
          funext r
          refine Fin.lastCases ?_ (fun t => ?_) r
          · simp [liftTwoToOne]
          · simp [liftTwoToOne]
        have hflip : flipBit z (Fin.last m) =
            Fin.snoc (Fin.init z) (!(z (Fin.last m))) := by
          funext r
          refine Fin.lastCases ?_ (fun s => ?_) r
          · simp
          · simp [Fin.castSucc_ne_last s, Fin.init]
        rw [hflip]
        have hz_eq : (fun i => z (liftTwoToOne π' i)) =
            Fin.snoc (fun t => Fin.init z (π' t)) (z (Fin.last m)) := by
          have := hlift (z (Fin.last m))
          simpa [Fin.snoc_init_self] using this
        rw [hz_eq, hlift]
        cases z (Fin.last m)
        · rfl
        · exact ne_comm
      rw [hPiv'] at h1
      have heps6 : min (β_pb / 2) (1 / 4) ≤ β_pb / 2 := min_le_left _ _
      linarith
    have havg_fin : β_fin ≤ ((twoToOneMaps m).card : ℝ)⁻¹ *
        ∑ π' ∈ twoToOneMaps m,
          influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
            (Fin.last m) := by
      have hT_pos : (0 : ℝ) < (twoToOneMaps m).card :=
        Nat.cast_pos.2 (twoToOneMaps_nonempty m).card_pos
      have hsum_le : ((twoToOneMaps m).card : ℝ)⁻¹ *
            ∑ π' ∈ twoToOneMaps m, distExpect ((Ω a).weight m) (minor (boolReal h_j) π') ≤
          (lam₆ ^ 2)⁻¹ * (((twoToOneMaps m).card : ℝ)⁻¹ * ∑ π' ∈ twoToOneMaps m,
            influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
              (Fin.last m)) + β_pb / 2 := by
        calc ((twoToOneMaps m).card : ℝ)⁻¹ *
                ∑ π' ∈ twoToOneMaps m, distExpect ((Ω a).weight m) (minor (boolReal h_j) π')
            ≤ ((twoToOneMaps m).card : ℝ)⁻¹ *
                ∑ π' ∈ twoToOneMaps m, ((lam₆ ^ 2)⁻¹ *
                  influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
                    (Fin.last m) + β_pb / 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π' _ => hlink π') (by positivity)
          _ = (lam₆ ^ 2)⁻¹ * (((twoToOneMaps m).card : ℝ)⁻¹ * ∑ π' ∈ twoToOneMaps m,
                influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
                  (Fin.last m)) + β_pb / 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
                mul_add]
              field_simp [hT_pos.ne']
      have hdiff : β_pb / 2 ≤ (lam₆ ^ 2)⁻¹ * (((twoToOneMaps m).card : ℝ)⁻¹ *
          ∑ π' ∈ twoToOneMaps m,
            influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
              (Fin.last m)) := by linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ lam₆ ^ 2)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul
    have hprob := finset_prob_ge_half_of_avg (twoToOneMaps m) (twoToOneMaps_nonempty m)
      (fun π' => influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
        (Fin.last m))
      (fun π' _ => (Ω a).influence_boolReal_le_one (Nat.succ_pos m) _ _) hβfin.le havg_fin
    exact (le_div_iff₀ (Nat.cast_pos.2 (twoToOneMaps_nonempty m).card_pos)).1 hprob
  have hT_pos : (0 : ℝ) < (twoToOneMaps (m + 1)).card :=
    Nat.cast_pos.2 (twoToOneMaps_nonempty (m + 1)).card_pos
  rw [le_div_iff₀ hT_pos, ← Finset.sum_boole (s := twoToOneMaps (m + 1)), sum_twoToOneMaps_succ]
  have hterm_eq (j : Fin (2 * m + 1)) (k : Fin (m + 1)) (π' : Fin (2 * m) → Fin m) :
      influence ((Ω a).weight (m + 1)) (boolReal (minor f₀ (composeTwoToOne j k π')))
        (composeTwoToOne j k π' (Fin.last (2 * m + 1))) =
      influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
        (Fin.last m) := by
    have hlast : composeTwoToOne j k π' (Fin.last (2 * m + 1)) = outPerm k (Fin.last m) := by
      simp [composeTwoToOne, (Fin.castSucc_ne_last j).symm, outPerm]
    rw [minor_composeTwoToOne_eq f₀ j k π', hlast]
    exact influence_comp_perm (hsym a ha) (minor (gJ j) (liftTwoToOne π')) (outPerm k) (Fin.last m)
  simp_rw [hterm_eq]
  have hinner_ge (j : Fin (2 * m + 1)) (hj : j ∈ GoodJ) :
      ((m + 1 : ℕ) : ℝ) * (β_fin / 2 * ((twoToOneMaps m).card : ℝ)) ≤
        ∑ k : Fin (m + 1), ∑ π' ∈ twoToOneMaps m,
          if τ ≤ influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
            (Fin.last m) then (1 : ℝ) else 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_boole]
    refine (hStepII j hj).trans (Nat.cast_le.2 (Finset.card_le_card fun π' hπ' => ?_))
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hπ'
    exact Finset.mem_filter.2 ⟨hm1, le_trans (min_le_left _ _) hm2⟩
  have htotal_ge : (GoodJ.card : ℝ) * (((m + 1 : ℕ) : ℝ) *
        (β_fin / 2 * ((twoToOneMaps m).card : ℝ))) ≤
      ∑ j : Fin (2 * m + 1), ∑ k : Fin (m + 1), ∑ π' ∈ twoToOneMaps m,
        if τ ≤ influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
          (Fin.last m) then (1 : ℝ) else 0 := by
    calc (GoodJ.card : ℝ) * (((m + 1 : ℕ) : ℝ) * (β_fin / 2 * ((twoToOneMaps m).card : ℝ)))
        = ∑ _j ∈ GoodJ, ((m + 1 : ℕ) : ℝ) * (β_fin / 2 * ((twoToOneMaps m).card : ℝ)) := by simp
      _ ≤ ∑ j ∈ GoodJ, ∑ k : Fin (m + 1), ∑ π' ∈ twoToOneMaps m,
            if τ ≤ influence ((Ω a).weight (m + 1)) (boolReal (minor (gJ j) (liftTwoToOne π')))
              (Fin.last m) then (1 : ℝ) else 0 := Finset.sum_le_sum hinner_ge
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun j =>
          Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun π' _ => by split_ifs <;> norm_num
  have hcard_cast : ((twoToOneMaps (m + 1)).card : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((twoToOneMaps m).card : ℝ) := by
    exact_mod_cast card_twoToOneMaps_succ m
  calc τ * ((twoToOneMaps (m + 1)).card : ℝ)
      ≤ ((δ₀ / 2) * (β_fin / 2)) *
          (((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((twoToOneMaps m).card : ℝ)) := by
        rw [hcard_cast]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = (δ₀ / 2 * ((2 * m + 1 : ℕ) : ℝ)) *
          (((m + 1 : ℕ) : ℝ) * (β_fin / 2 * ((twoToOneMaps m).card : ℝ))) := by ring
    _ ≤ (GoodJ.card : ℝ) * (((m + 1 : ℕ) : ℝ) * (β_fin / 2 * ((twoToOneMaps m).card : ℝ))) :=
        mul_le_mul_of_nonneg_right hGoodJ (by positivity)
    _ ≤ _ := htotal_ge

/-- **Influence Preservation Lemma** (Lemma 3.2, `s.reasonable_distributions.tex:49-55`). -/
theorem influence_preservation_lemma {Ω : DistFamily} (hΩ : IsReasonable Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (γ τ : ℝ), 0 < γ ∧ 0 < τ ∧
      ∀ (n : ℕ), N ≤ 2 * n → ∀ (f : (Fin (2 * n) → Bool) → Bool),
        totalInfluence (Ω.weight (2 * n)) (boolReal f) ≤ γ * ((2 * n : ℕ) : ℝ) →
        ∀ i : Fin (2 * n), δ ≤ influence (Ω.weight (2 * n)) (boolReal f) i →
          τ ≤ (((twoToOneMaps n).filter fun π =>
            τ ≤ influence (Ω.weight n) (boolReal (minor f π)) (π i)).card : ℝ) /
            ((twoToOneMaps n).card : ℝ) := by
  obtain ⟨N, γ, τ, hγ, hτ, hmain⟩ :=
    uniform_influence_preservation_lemma ((isReasonable_iff_uniform Ω).1 hΩ) hδ
  exact ⟨N, γ, τ, hγ, hτ, fun n hn f hI i hi => hmain () (Set.mem_univ ()) n hn f hI i hi⟩

end Papers.arxiv_2604_22742
