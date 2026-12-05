module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Lv, Chengjin Ni, Manqin Wang, Shenli
   He, "Global Convergence of Detailed Balanced Mass Action Systems", arXiv:2610.30808 (v1),
   https://arxiv.org/abs/2610.30808. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30808.Defs

/-!
# Network Cut-Flux Dominance, Monomial Ordering, and Sign Tolerance

Elementary network and monomial estimates from Section 3.1.3:
cut-flux dominance along weakly reversible reaction networks, monomial bounds from exponent
gaps, and pointwise sign margins for finite families of directions.

## Main declarations

* `Papers.arxiv_2610_30808.cut_flux_dominance`: for a weakly reversible network, if
  monomials are ordered along `r` with ratio `δ` and `δ * κ_tot ≤ κ e` for every reaction `e`,
  then `r · rateField N κ x ≥ 0`.
* `Papers.arxiv_2610_30808.monomial_ordering_of_exponent_gap`: for `h ∈ (0, 1]` and
  `p · (z - y) ≥ H`, `(h^p)^z ≤ h^H * (h^p)^y`.
* `Papers.arxiv_2610_30808.exists_sign_tolerance`: pointwise sign-preserving radius
  `E : ℝ^d → (0, 1/2]` for a finite set of test vectors `𝒟`.
* `Papers.arxiv_2610_30808.exists_uniform_exponent_gap`: uniform positive lower bound
  `H ∈ (0, 1]` for `|r · v| / 2` across finite sets `𝒜` and `𝒟`.

## Source correspondence

* Section 3.1.3, Lemma 3.2, Lemma 3.3, Lemma 3.4 (`main.tex:154-198`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_30808

open Finset

public section

/-- Linear height `r · y` of a complex `y ∈ ℕ^d` along direction `r ∈ ℝ^d`. -/
@[expose] def complexHeight {d : ℕ} (r : Fin d → ℝ) (y : Fin d → ℕ) : ℝ :=
  dotProduct r (fun i ↦ (y i : ℝ))

@[simp]
lemma complexHeight_apply {d : ℕ} (r : Fin d → ℝ) (y : Fin d → ℕ) :
    complexHeight r y = dotProduct r (fun i ↦ (y i : ℝ)) := rfl

/-- Upward reactions crossing cut height `c`: `r · s(e) ≤ c < r · t(e)`. -/
noncomputable def upwardCut {d : ℕ} (N : CRN d) (r : Fin d → ℝ) (c : ℝ) :
    Finset (RxnIdx N) :=
  Finset.univ.filter fun e ↦ complexHeight r (sourceComplex e) ≤ c ∧
    c < complexHeight r (targetComplex e)

@[simp]
lemma mem_upwardCut {d : ℕ} {N : CRN d} {r : Fin d → ℝ} {c : ℝ} {e : RxnIdx N} :
    e ∈ upwardCut N r c ↔
      complexHeight r (sourceComplex e) ≤ c ∧ c < complexHeight r (targetComplex e) := by
  unfold upwardCut
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ e)

/-- Downward reactions crossing cut height `c`: `r · t(e) ≤ c < r · s(e)`. -/
noncomputable def downwardCut {d : ℕ} (N : CRN d) (r : Fin d → ℝ) (c : ℝ) :
    Finset (RxnIdx N) :=
  Finset.univ.filter fun e ↦ complexHeight r (targetComplex e) ≤ c ∧
    c < complexHeight r (sourceComplex e)

@[simp]
lemma mem_downwardCut {d : ℕ} {N : CRN d} {r : Fin d → ℝ} {c : ℝ} {e : RxnIdx N} :
    e ∈ downwardCut N r c ↔
      complexHeight r (targetComplex e) ≤ c ∧ c < complexHeight r (sourceComplex e) := by
  unfold downwardCut
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ e)

/-- Net upward reaction flux across cut height `c`. -/
noncomputable def cutFlux {d : ℕ} (N : CRN d) (κ : RxnIdx N → ℝ) (r : Fin d → ℝ) (x : Fin d → ℝ)
    (c : ℝ) : ℝ :=
  (∑ e ∈ upwardCut N r c, κ e * xPow x (sourceComplex e)) -
    (∑ e ∈ downwardCut N r c, κ e * xPow x (sourceComplex e))

private lemma exists_upward_on_chain {d : ℕ} {N : CRN d} {r : Fin d → ℝ} {c : ℝ}
    {k : ℕ} {cs : ℕ → Fin d → ℕ}
    (hstep : ∀ j < k, (cs j, cs (j + 1)) ∈ N.reactions)
    (hstart : complexHeight r (cs 0) ≤ c) (hend : c < complexHeight r (cs k)) :
    ∃ (j : ℕ) (hj : j < k),
      (⟨(cs j, cs (j + 1)), hstep j hj⟩ : RxnIdx N) ∈ upwardCut N r c := by
  induction k with
  | zero => linarith
  | succ k ih =>
    by_cases hk : c < complexHeight r (cs k)
    · obtain ⟨j, hj, hmem⟩ := ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) hk
      exact ⟨j, Nat.lt_succ_of_lt hj, hmem⟩
    · push Not at hk
      refine ⟨k, Nat.lt_succ_self k, ?_⟩
      rw [mem_upwardCut]
      exact ⟨hk, hend⟩

/-- Nonnegativity of net cut flux `Q(c) ≥ 0` at every height `c` for weakly reversible systems
under monomial ordering `(O)` and rate dominance `(Q)`. -/
lemma cutFlux_nonneg {d : ℕ} {N : CRN d} (hWR : IsWeaklyReversible N)
    {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e) {x : Fin d → ℝ} (hx : InOpenOrthant x)
    (r : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hO : ∀ y ∈ N.complexes, ∀ z ∈ N.complexes,
      complexHeight r y < complexHeight r z → xPow x z ≤ δ * xPow x y)
    (hQ : ∀ e : RxnIdx N, δ * totalRate N κ ≤ κ e) (c : ℝ) :
    0 ≤ cutFlux N κ r x c := by
  by_cases hD : (downwardCut N r c).Nonempty
  · obtain ⟨e₀, he₀⟩ := hD
    simp only [downwardCut, Finset.mem_filter, Finset.mem_univ, true_and] at he₀
    obtain ⟨k, cs, _, h0, hk_eq, hstep⟩ := (isWeaklyReversible_iff_chain N).1 hWR e₀.1 e₀.2
    have hstart : complexHeight r (cs 0) ≤ c := by simpa [h0] using he₀.1
    have hend : c < complexHeight r (cs k) := by simpa [hk_eq] using he₀.2
    obtain ⟨j, hj, hg⟩ := exists_upward_on_chain hstep hstart hend
    let g : RxnIdx N := ⟨(cs j, cs (j + 1)), hstep j hj⟩
    have hg_cut : complexHeight r (sourceComplex g) ≤ c := by
      simpa [upwardCut] using (Finset.mem_filter.1 hg).2.1
    have hdown_le :
        ∑ e' ∈ downwardCut N r c, κ e' * xPow x (sourceComplex e') ≤
          (∑ e' ∈ downwardCut N r c, κ e') * (δ * xPow x (sourceComplex g)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e' he' ↦ ?_
      have he'_gt : c < complexHeight r (sourceComplex e') :=
        (Finset.mem_filter.1 he').2.2
      have hord : complexHeight r (sourceComplex g) < complexHeight r (sourceComplex e') :=
        lt_of_le_of_lt hg_cut he'_gt
      have hmon : xPow x (sourceComplex e') ≤ δ * xPow x (sourceComplex g) :=
        hO _ (sourceComplex_mem g) _ (sourceComplex_mem e') hord
      exact mul_le_mul_of_nonneg_left hmon (hκ e').le
    have hsum_le_tot : ∑ e' ∈ downwardCut N r c, κ e' ≤ totalRate N κ :=
      Finset.sum_le_univ_sum_of_nonneg fun e' ↦ (hκ e').le
    have hstep1 :
        (∑ e' ∈ downwardCut N r c, κ e') * (δ * xPow x (sourceComplex g)) ≤
          (δ * totalRate N κ) * xPow x (sourceComplex g) := by
      have h1 : (∑ e' ∈ downwardCut N r c, κ e') * δ ≤ δ * totalRate N κ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hsum_le_tot hδ
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h1 (xPow_pos hx _).le
    have hstep2 :
        (δ * totalRate N κ) * xPow x (sourceComplex g) ≤ κ g * xPow x (sourceComplex g) :=
      mul_le_mul_of_nonneg_right (hQ g) (xPow_pos hx _).le
    have hstep3 :
        κ g * xPow x (sourceComplex g) ≤
          ∑ e'' ∈ upwardCut N r c, κ e'' * xPow x (sourceComplex e'') :=
      Finset.single_le_sum (fun e'' _ ↦ mul_nonneg (hκ e'').le (xPow_pos hx _).le) hg
    have htot :
        ∑ e' ∈ downwardCut N r c, κ e' * xPow x (sourceComplex e') ≤
          ∑ e'' ∈ upwardCut N r c, κ e'' * xPow x (sourceComplex e'') :=
      hdown_le.trans (hstep1.trans (hstep2.trans hstep3))
    unfold cutFlux
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    unfold cutFlux
    rw [hD, Finset.sum_empty, sub_zero]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hκ e).le (xPow_pos hx _).le

private noncomputable def nextCutHeight (H : Finset ℝ) (c : ℝ) : ℝ :=
  if h : (H.filter fun u ↦ c < u).Nonempty then (H.filter fun u ↦ c < u).min' h else c

private lemma le_nextCutHeight (H : Finset ℝ) (c : ℝ) : c ≤ nextCutHeight H c := by
  unfold nextCutHeight
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2.le
  · exact le_rfl

private lemma telescope_cut_heights (H : Finset ℝ) {u v : ℝ} (hu : u ∈ H) (hv : v ∈ H)
    (huv : u ≤ v) :
    ∑ c ∈ H.filter fun c ↦ u ≤ c ∧ c < v, (nextCutHeight H c - c) = v - u := by
  let S : Finset ℝ := H.filter fun c ↦ u ≤ c ∧ c < v
  change ∑ c ∈ S, (nextCutHeight H c - c) = v - u
  have hcard : ∀ n : ℕ, ∀ u ∈ H, u ≤ v → (H.filter fun c ↦ u ≤ c ∧ c < v).card = n →
      ∑ c ∈ H.filter fun c ↦ u ≤ c ∧ c < v, (nextCutHeight H c - c) = v - u := by
    intro n
    induction n with
    | zero =>
      intro u hu huv h0
      have hemp : H.filter (fun c ↦ u ≤ c ∧ c < v) = ∅ := Finset.card_eq_zero.1 h0
      have huv_eq : u = v := by
        by_contra hne
        have hlt : u < v := lt_of_le_of_ne huv hne
        have hmem : u ∈ H.filter (fun c ↦ u ≤ c ∧ c < v) :=
          Finset.mem_filter.2 ⟨hu, le_rfl, hlt⟩
        rw [hemp] at hmem
        simp at hmem
      rw [hemp, Finset.sum_empty, huv_eq, sub_self]
    | succ n ih =>
      intro u hu huv hsucc
      have hne : (H.filter fun c ↦ u ≤ c ∧ c < v).Nonempty := Finset.card_pos.1 (by omega)
      have huv_lt : u < v := by
        obtain ⟨c, hc⟩ := hne
        have hc' := Finset.mem_filter.1 hc
        exact lt_of_le_of_lt hc'.2.1 hc'.2.2
      have habove : (H.filter fun w ↦ u < w).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hv, huv_lt⟩⟩
      let u' := nextCutHeight H u
      have hu'_eq : u' = (H.filter fun w ↦ u < w).min' habove := by
        simp [u', nextCutHeight, habove]
      have hu'_mem : u' ∈ H := by
        rw [hu'_eq]
        exact (Finset.mem_filter.1 (Finset.min'_mem _ habove)).1
      have hu_lt_u' : u < u' := by
        rw [hu'_eq]
        exact (Finset.mem_filter.1 (Finset.min'_mem _ habove)).2
      have hu'_le_v : u' ≤ v := by
        rw [hu'_eq]
        exact Finset.min'_le _ v (Finset.mem_filter.2 ⟨hv, huv_lt⟩)
      have hsplit : H.filter (fun c ↦ u ≤ c ∧ c < v) =
          insert u (H.filter (fun c ↦ u' ≤ c ∧ c < v)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hcH, huc, hcv⟩
          rcases eq_or_lt_of_le huc with rfl | hlt
          · exact Or.inl rfl
          · refine Or.inr ⟨hcH, ?_, hcv⟩
            rw [hu'_eq]
            exact Finset.min'_le _ c (Finset.mem_filter.2 ⟨hcH, hlt⟩)
        · rintro (rfl | ⟨hcH, hu'c, hcv⟩)
          · exact ⟨hu, le_rfl, huv_lt⟩
          · exact ⟨hcH, le_trans hu_lt_u'.le hu'c, hcv⟩
      have hnotmem : u ∉ H.filter (fun c ↦ u' ≤ c ∧ c < v) := by
        simp only [Finset.mem_filter, not_and]
        intro _ hu'u
        linarith
      have hcard' : (H.filter fun c ↦ u' ≤ c ∧ c < v).card = n := by
        rw [hsplit, Finset.card_insert_of_notMem hnotmem] at hsucc
        omega
      rw [hsplit, Finset.sum_insert hnotmem, ih u' hu'_mem hu'_le_v hcard']
      dsimp [u']
      ring
  exact hcard S.card u hu huv rfl

/-- Cut-flux dominance (Lemma 3.2): for a weakly reversible mass-action network with positive
rates, if `x ∈ ℝ_{>0}^d`, `r ∈ ℝ^d`, and `δ ≥ 0` satisfy `(O)` (`r · y < r · z → x^z ≤ δ x^y`)
and `(Q)` (`δ * κ_tot ≤ κ e` for all `e`), then `r · f(x) ≥ 0`. -/
theorem cut_flux_dominance {d : ℕ} {N : CRN d} (hWR : IsWeaklyReversible N)
    {κ : RxnIdx N → ℝ} (hκ : ∀ e, 0 < κ e) {x : Fin d → ℝ} (hx : InOpenOrthant x)
    (r : Fin d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hO : ∀ y ∈ N.complexes, ∀ z ∈ N.complexes,
      complexHeight r y < complexHeight r z → xPow x z ≤ δ * xPow x y)
    (hQ : ∀ e : RxnIdx N, δ * totalRate N κ ≤ κ e) :
    0 ≤ dotProduct r (rateField N κ x) := by
  let H : Finset ℝ := N.complexes.image (complexHeight r)
  have hdot_expand : dotProduct r (rateField N κ x) =
      ∑ e : RxnIdx N, (κ e * xPow x (sourceComplex e)) *
        (complexHeight r (targetComplex e) - complexHeight r (sourceComplex e)) := by
    simp only [dotProduct, rateField_apply, complexHeight_apply, mul_sum, mul_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Finset.sum_sub_distrib, sourceComplex_apply, targetComplex_apply]
    refine congrArg₂ (· - ·) ?_ ?_ <;>
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_ite : ∀ (P : ℝ → Prop) [DecidablePred P],
      ∑ c ∈ H, (nextCutHeight H c - c) * (if P c then (1 : ℝ) else 0) =
        ∑ c ∈ H.filter P, (nextCutHeight H c - c) := by
    intro P _
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
  have hdiff_eq : ∀ e : RxnIdx N,
      complexHeight r (targetComplex e) - complexHeight r (sourceComplex e) =
        ∑ c ∈ H, (nextCutHeight H c - c) *
          ((if e ∈ upwardCut N r c then 1 else 0) -
            (if e ∈ downwardCut N r c then 1 else 0)) := by
    intro e
    set u := complexHeight r (sourceComplex e)
    set v := complexHeight r (targetComplex e)
    have hu : u ∈ H := Finset.mem_image_of_mem _ (sourceComplex_mem e)
    have hv : v ∈ H := Finset.mem_image_of_mem _ (targetComplex_mem e)
    rcases lt_trichotomy u v with huv | huv | hvu
    · have hdown : ∀ c, e ∉ downwardCut N r c := by
        intro c hc
        have hc' := Finset.mem_filter.1 hc
        linarith
      have hup : ∀ c, e ∈ upwardCut N r c ↔ u ≤ c ∧ c < v := by
        intro c
        simp [u, v]
      simp only [hdown, ↓reduceIte, sub_zero]
      rw [hsum_ite]
      have hfilt : H.filter (fun c ↦ e ∈ upwardCut N r c) =
          H.filter (fun c ↦ u ≤ c ∧ c < v) := by
        ext c
        simp [hup]
      rw [hfilt]
      exact (telescope_cut_heights H hu hv huv.le).symm
    · have hup : ∀ c, e ∉ upwardCut N r c := by
        intro c hc
        have hc' := Finset.mem_filter.1 hc
        linarith
      have hdown : ∀ c, e ∉ downwardCut N r c := by
        intro c hc
        have hc' := Finset.mem_filter.1 hc
        linarith
      simp [huv, hup, hdown]
    · have hup : ∀ c, e ∉ upwardCut N r c := by
        intro c hc
        have hc' := Finset.mem_filter.1 hc
        linarith
      have hdown : ∀ c, e ∈ downwardCut N r c ↔ v ≤ c ∧ c < u := by
        intro c
        simp [u, v]
      simp only [hup, ↓reduceIte, zero_sub, mul_neg]
      rw [Finset.sum_neg_distrib, hsum_ite]
      have hfilt : H.filter (fun c ↦ e ∈ downwardCut N r c) =
          H.filter (fun c ↦ v ≤ c ∧ c < u) := by
        ext c
        simp [hdown]
      rw [hfilt]
      have htel := telescope_cut_heights H hv hu hvu.le
      linarith
  rw [hdot_expand]
  simp_rw [hdiff_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcut_id : ∀ c ∈ H,
      ∑ e : RxnIdx N, (κ e * xPow x (sourceComplex e)) *
        ((nextCutHeight H c - c) *
          ((if e ∈ upwardCut N r c then 1 else 0) -
            (if e ∈ downwardCut N r c then 1 else 0))) =
        (nextCutHeight H c - c) * cutFlux N κ r x c := by
    intro c _
    have hrew : ∀ e : RxnIdx N,
        (κ e * xPow x (sourceComplex e)) *
          ((nextCutHeight H c - c) *
            ((if e ∈ upwardCut N r c then 1 else 0) -
              (if e ∈ downwardCut N r c then 1 else 0))) =
          (nextCutHeight H c - c) *
            ((if e ∈ upwardCut N r c then κ e * xPow x (sourceComplex e) else 0) -
              (if e ∈ downwardCut N r c then κ e * xPow x (sourceComplex e) else 0)) := by
      intro e
      split_ifs <;> ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_filter]
    congr 1
    unfold cutFlux
    congr 1 <;>
    · congr 1
      ext e
      simp
  rw [Finset.sum_congr rfl hcut_id]
  exact Finset.sum_nonneg fun c _ ↦
    mul_nonneg (sub_nonneg.2 (le_nextCutHeight H c)) (cutFlux_nonneg hWR hκ hx r hδ hO hQ c)

/-- Monomial ordering from an exponent gap (Lemma 3.3): if `h ∈ (0, 1]`, `p ∈ ℝ^d`, `H ∈ ℝ`, and
`y, z ∈ ℕ^d` satisfy `p · (z - y) ≥ H`, then `(h^p)^z ≤ h^H * (h^p)^y`. -/
theorem monomial_ordering_of_exponent_gap {d : ℕ} {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (p : Fin d → ℝ) (H : ℝ) (y z : Fin d → ℕ)
    (hgap : H ≤ dotProduct p (fun i ↦ (z i : ℝ) - (y i : ℝ))) :
    xPow (hPow h p) z ≤ h ^ H * xPow (hPow h p) y := by
  rw [hPow_xPow_eq hh0 p y z]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hh0 hh1 hgap)
    (xPow_pos (hPow_pos hh0 p) y).le

/-- Pointwise sign tolerance for a finite set of vectors `𝒟 ⊂ ℝ^d` (Lemma 3.4(a)): there exists
`E : ℝ^d → ℝ` with `0 < E r ≤ 1/2` for all `r` such that whenever `‖p - r‖ < E r` and `v ∈ 𝒟`
satisfies `r · v ≠ 0`, `|p · v| > |r · v| / 2` and `p · v` has the same strict sign as `r · v`. -/
theorem exists_sign_tolerance {d : ℕ} (𝒟 : Finset (Fin d → ℝ)) :
    ∃ E : (Fin d → ℝ) → ℝ,
      (∀ r : Fin d → ℝ, 0 < E r ∧ E r ≤ 1 / 2) ∧
      ∀ (r p : Fin d → ℝ), ‖p - r‖ < E r → ∀ v ∈ 𝒟, dotProduct r v ≠ 0 →
        |dotProduct r v| / 2 < |dotProduct p v| ∧
          (0 < dotProduct r v → 0 < dotProduct p v) ∧
          (dotProduct r v < 0 → dotProduct p v < 0) := by
  let L : ℝ := 1 + ∑ v ∈ 𝒟, ∑ i : Fin d, |v i|
  have hL_ge_one : 1 ≤ L := by
    have hnonneg : 0 ≤ ∑ v ∈ 𝒟, ∑ i : Fin d, |v i| :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    dsimp [L]
    linarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  let m : (Fin d → ℝ) → ℝ := fun r ↦
    if h : (𝒟.filter fun v ↦ dotProduct r v ≠ 0).Nonempty then
      ((𝒟.filter fun v ↦ dotProduct r v ≠ 0).image fun v ↦ |dotProduct r v|).min' (h.image _)
    else 1
  have hm_pos : ∀ r, 0 < m r := by
    intro r
    dsimp [m]
    split_ifs with h
    · rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      exact abs_pos.2 (Finset.mem_filter.1 hv).2
    · exact zero_lt_one
  let E : (Fin d → ℝ) → ℝ := fun r ↦ min (1 / 2) (m r / (2 * L))
  refine ⟨E, fun r ↦ ⟨lt_min (by norm_num) (div_pos (hm_pos r) (by positivity)), min_le_left _ _⟩,
    ?_⟩
  intro r p hpr v hv hrv
  have hv_sum_lt : ∑ i : Fin d, |v i| < L := by
    have hle : ∑ i : Fin d, |v i| ≤ ∑ w ∈ 𝒟, ∑ i : Fin d, |w i| :=
      Finset.single_le_sum (f := fun w ↦ ∑ i : Fin d, |w i|)
        (fun w _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _) hv
    dsimp [L]
    linarith
  have hm_le : m r ≤ |dotProduct r v| := by
    have hne : (𝒟.filter fun w ↦ dotProduct r w ≠ 0).Nonempty :=
      ⟨v, Finset.mem_filter.2 ⟨hv, hrv⟩⟩
    dsimp [m]
    rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hrv⟩))
  have hdiff : |dotProduct p v - dotProduct r v| ≤ ‖p - r‖ * ∑ i : Fin d, |v i| := by
    have hrew : dotProduct p v - dotProduct r v = ∑ i : Fin d, (p i - r i) * v i := by
      simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [hrew]
    calc |∑ i : Fin d, (p i - r i) * v i|
      _ ≤ ∑ i : Fin d, |(p i - r i) * v i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |p i - r i| * |v i| := by simp [abs_mul]
      _ ≤ ∑ i : Fin d, ‖p - r‖ * |v i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (p - r) i) (abs_nonneg _)
      _ = ‖p - r‖ * ∑ i : Fin d, |v i| := by rw [Finset.mul_sum]
  have hstrict : |dotProduct p v - dotProduct r v| < |dotProduct r v| / 2 := by
    have h1 : ‖p - r‖ * ∑ i : Fin d, |v i| < E r * L := by
      have hpr_pos : 0 ≤ ‖p - r‖ := norm_nonneg _
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)) with h0 | hpos
      · rw [← h0, mul_zero]
        exact mul_pos (lt_min (by norm_num) (div_pos (hm_pos r) (by positivity))) hL_pos
      · exact mul_lt_mul'' hpr hv_sum_lt hpr_pos (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    have h2 : E r * L ≤ m r / 2 := by
      calc E r * L ≤ (m r / (2 * L)) * L :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hL_pos.le
        _ = m r / 2 := by field_simp [hL_pos.ne']
    linarith
  have hgt : |dotProduct r v| / 2 < |dotProduct p v| := by
    have htri : |dotProduct r v| - |dotProduct p v| ≤ |dotProduct r v - dotProduct p v| :=
      abs_sub_abs_le_abs_sub _ _
    rw [abs_sub_comm] at htri
    linarith
  rw [abs_sub_lt_iff] at hstrict
  refine ⟨hgt, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rw [abs_of_pos hpos] at hstrict
    linarith [hstrict.2]
  · rw [abs_of_neg hneg] at hstrict
    linarith [hstrict.1]

/-- Uniform positive exponent gap for finite sets `𝒜` and `𝒟` (Lemma 3.4(b)): there exists
`H ∈ (0, 1]` such that `H ≤ |r · v| / 2` for every `r ∈ 𝒜` and `v ∈ 𝒟` with `r · v ≠ 0`. -/
theorem exists_uniform_exponent_gap {d : ℕ} (𝒜 𝒟 : Finset (Fin d → ℝ)) :
    ∃ H : ℝ, 0 < H ∧ H ≤ 1 ∧
      ∀ r ∈ 𝒜, ∀ v ∈ 𝒟, dotProduct r v ≠ 0 → H ≤ |dotProduct r v| / 2 := by
  let S : Finset ℝ :=
    ((𝒜 ×ˢ 𝒟).filter fun p ↦ dotProduct p.1 p.2 ≠ 0).image fun p ↦ |dotProduct p.1 p.2| / 2
  by_cases hS : S.Nonempty
  · refine ⟨min 1 (S.min' hS), lt_min zero_lt_one ?_, min_le_left _ _, fun r hr v hv hrv ↦ ?_⟩
    · rw [Finset.lt_min'_iff]
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
      have hp0 := (Finset.mem_filter.1 hp).2
      exact half_pos (abs_pos.2 hp0)
    · have hmem : |dotProduct r v| / 2 ∈ S :=
        Finset.mem_image.2 ⟨(r, v),
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr, hv⟩, hrv⟩, rfl⟩
      exact le_trans (min_le_right _ _) (Finset.min'_le S _ hmem)
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, le_rfl, fun r hr v hv hrv ↦ ?_⟩
    exfalso
    have hmem : |dotProduct r v| / 2 ∈ S :=
      Finset.mem_image.2 ⟨(r, v),
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr, hv⟩, hrv⟩, rfl⟩
    rw [hS] at hmem
    simp at hmem

end

end Papers.arxiv_2610_30808
