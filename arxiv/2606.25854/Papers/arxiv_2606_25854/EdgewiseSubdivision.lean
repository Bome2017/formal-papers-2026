module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.EdgewiseComplex
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Diameter Contraction and Optimality for $k$-Fold Edgewise Subdivision

Diameter contraction estimate $\min\{1, \lfloor(d + 1) / 2\rfloor / k\}\,\mathrm{diam}(\sigma)$
(Appendix B.1 Proposition and Eq. `(eq:shrinking_classical_edgewise)`) and sharpness / optimality
both for the alternating collinear configuration and over non-degenerate $d$-simplices in
$\mathbb{R}^d$ for `arXiv:2606.25854v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.edgewiseVertexMap_gridKuhnVertex_succ_sub_castSucc`,
  `Papers.arxiv_2606_25854.edgewiseSubdivisionMaxDiam_le`,
  `Papers.arxiv_2606_25854.edgewiseSubdivisionMaxDiam_le_euclidean`,
  `Papers.arxiv_2606_25854.edgewiseSubdivisionMaxDiam_simplex_le`:
  shape-vector identity $w_{m+1} - w_m = -\frac{1}{k}(v_{\pi(m)+1} - v_{\pi(m)})$ and the
  maximal consecutive-block contraction estimate
  $\mathrm{max\,diam}(\mathrm{sub}_k(\sigma)) \le
  \min\{1, \lfloor(d+1)/2\rfloor / k\}\,\mathrm{diam}(\sigma)$.
- `Papers.arxiv_2606_25854.alternatingVertices`,
  `Papers.arxiv_2606_25854.diam_range_alternatingVertices`,
  `Papers.arxiv_2606_25854.edgewiseSubdivisionMaxDiam_alternatingVertices`,
  `Papers.arxiv_2606_25854.exists_simplex_gt_mul_diam_edgewiseSubdivision`:
  exact attainment on the alternating $\{0, e_1\}$ configuration and optimality over all
  non-degenerate $d$-simplices `Affine.Simplex ℝ (EucSpace d) d` ($d \ge 1$, $k \ge 2$).

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{eq:shrinking_classical_edgewise}`,
    `\label{eq:proof_shrinking_classical_edgewise}`:
    `edgewiseVertexMap_gridKuhnVertex_succ_sub_castSucc`, `edgewiseSubdivisionMaxDiam_le`,
    `edgewiseSubdivisionMaxDiam_le_euclidean`, `edgewiseSubdivisionMaxDiam_simplex_le`,
    `alternatingVertices`, `diam_range_alternatingVertices`,
    `edgewiseSubdivisionMaxDiam_alternatingVertices`,
    `exists_simplex_gt_mul_diam_edgewiseSubdivision`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset

/-! ### Section 2: Diameter Contraction Bound (Appendix B.1 Proposition) -/

/-- Shape-vector step identity for any grid Kuhn $d$-simplex $(b, \pi)$ at resolution $k \ge 1$:
consecutive embedded vertices satisfy
$w_{m + 1} - w_m = -\frac{1}{k}(v_{\pi(m) + 1} - v_{\pi(m)})$. -/
theorem edgewiseVertexMap_gridKuhnVertex_succ_sub_castSucc {E : Type*} [AddCommGroup E]
    [Module ℝ E] {d k : ℕ} (_hk : 1 ≤ k) (v : Fin (d + 1) → E)
    {b : Fin d → ℤ} {π : Equiv.Perm (Fin d)} (h : IsGridKuhnSimplex d k b π) (m : Fin d) :
    edgewiseVertexMap k v (gridKuhnVertex h m.succ) -
        edgewiseVertexMap k v (gridKuhnVertex h m.castSucc) =
      -(1 / (k : ℝ)) • (v (π m).succ - v (π m).castSucc) := by
  let r : Fin d := π m
  have hext_diff : ∀ p : Fin (d + 2),
      kuhnExtendedCoord d k (kuhnVertex b π m.succ) p -
        kuhnExtendedCoord d k (kuhnVertex b π m.castSucc) p =
      if p = r.castSucc.succ then 1 else 0 := by
    intro p
    cases p using Fin.cases with
    | zero =>
      have hne : (0 : Fin (d + 2)) ≠ r.castSucc.succ := (Fin.succ_ne_zero _).symm
      simp [hne]
    | succ p' =>
      cases p' using Fin.lastCases with
      | last =>
        have hne : (Fin.last (d + 1) : Fin (d + 2)) ≠ r.castSucc.succ := by
          intro heq; have := congrArg Fin.val heq; simp at this; have := r.isLt; omega
        rw [Fin.succ_last, kuhnExtendedCoord_last, kuhnExtendedCoord_last, sub_self]; simp [hne]
      | cast s =>
        rw [kuhnExtendedCoord_succ_castSucc, kuhnExtendedCoord_succ_castSucc]
        have hstep := congrFun (kuhnVertex_succ_sub_castSucc b π m) s
        simp only [Pi.sub_apply] at hstep; rw [hstep]
        by_cases hsr : s = r
        · subst hsr; simp [r]
        · have hne : s.castSucc.succ ≠ r.castSucc.succ :=
            (Fin.succ_injective _).ne ((Fin.castSucc_injective _).ne hsr)
          rw [Pi.single_eq_of_ne hsr]
          simp [hne]
  have hw_diff : ∀ i : Fin (d + 1),
      kuhnToSimplex (gridKuhnVertex h m.succ) i - kuhnToSimplex (gridKuhnVertex h m.castSucc) i =
        (if i = r.castSucc then (1 / (k : ℝ)) else 0) -
          if i = r.succ then (1 / (k : ℝ)) else 0 := by
    intro i
    rw [kuhnToSimplex_apply, kuhnToSimplex_apply, ← sub_div, ← Int.cast_sub,
      kuhnBarycentricWeight_def, kuhnBarycentricWeight_def, coe_gridKuhnVertex,
      coe_gridKuhnVertex]
    have hrearr : (kuhnExtendedCoord d k (kuhnVertex b π m.succ) i.succ -
        kuhnExtendedCoord d k (kuhnVertex b π m.succ) i.castSucc) -
        (kuhnExtendedCoord d k (kuhnVertex b π m.castSucc) i.succ -
          kuhnExtendedCoord d k (kuhnVertex b π m.castSucc) i.castSucc) =
        (kuhnExtendedCoord d k (kuhnVertex b π m.succ) i.succ -
          kuhnExtendedCoord d k (kuhnVertex b π m.castSucc) i.succ) -
        (kuhnExtendedCoord d k (kuhnVertex b π m.succ) i.castSucc -
          kuhnExtendedCoord d k (kuhnVertex b π m.castSucc) i.castSucc) := by ring
    rw [hrearr, hext_diff i.succ, hext_diff i.castSucc]
    have h1 : (i.succ = r.castSucc.succ) ↔ (i = r.castSucc) := Fin.succ_inj
    have h2 : (i.castSucc = r.castSucc.succ) ↔ (i = r.succ) := by
      have hsucc_eq : r.castSucc.succ = r.succ.castSucc := by ext; simp
      rw [hsucc_eq]; exact Fin.castSucc_inj
    simp only [h1, h2]
    have hcs_ne : r.castSucc ≠ r.succ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    rcases eq_or_ne i r.castSucc with rfl | hc1
    · simp only [↓reduceIte, hcs_ne, Int.cast_one, sub_zero]
    · rcases eq_or_ne i r.succ with rfl | hc2
      · simp only [hc1, ↓reduceIte, zero_sub, Int.cast_neg, Int.cast_one, neg_div, one_div]
      · simp [hc1, hc2]
  rw [edgewiseVertexMap_apply, edgewiseVertexMap_apply, ← Finset.sum_sub_distrib]
  simp_rw [← sub_smul, hw_diff, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [neg_smul, smul_sub]
  dsimp only [r]
  abel

/-- Maximal-consecutive-blocks inequality: for any subset $S \subseteq \{0, \dots, d - 1\}$ and any
points $u_0, \dots, u_d$ with pairwise distances at most $D \ge 0$,
$\lVert \sum_{r \in S} (u_{r + 1} - u_r) \rVert \le \lfloor (d + 1) / 2 \rfloor D$. -/
private theorem norm_sum_sub_succ_le {E : Type*} [SeminormedAddCommGroup E] :
    ∀ (d : ℕ) (S : Finset ℕ), S ⊆ Finset.range d →
      ∀ (u : ℕ → E) {D : ℝ}, 0 ≤ D → (∀ a ≤ d, ∀ b ≤ d, ‖u b - u a‖ ≤ D) →
        ‖∑ r ∈ S, (u (r + 1) - u r)‖ ≤ (((d + 1) / 2 : ℕ) : ℝ) * D := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S hS u D hD hu
    rcases d with _ | d'
    · have hS0 : S = ∅ := Finset.subset_empty.mp (Finset.range_zero ▸ hS)
      rw [hS0, Finset.sum_empty, norm_zero]; positivity
    · rcases d' with _ | d''
      · by_cases h0 : 0 ∈ S
        · have hSeq : S = {0} := by
            ext r; simp only [Finset.mem_singleton]
            exact ⟨fun hr ↦ by have := Finset.mem_range.mp (hS hr); omega, fun hr ↦ hr ▸ h0⟩
          rw [hSeq, Finset.sum_singleton]; simpa using hu 0 (by omega) 1 (by omega)
        · have hSeq : S = ∅ := by
            ext r; simp only [Finset.notMem_empty, iff_false]
            intro hr
            have hlt : r < 1 := Finset.mem_range.mp (hS hr)
            have hr0 : r = 0 := Nat.lt_one_iff.mp hlt
            exact h0 (hr0 ▸ hr)
          rw [hSeq, Finset.sum_empty, norm_zero]; positivity
      · let d := d'' + 2
        change S ⊆ Finset.range d at hS
        change (∀ a ≤ d, ∀ b ≤ d, ‖u b - u a‖ ≤ D) at hu
        change ‖∑ r ∈ S, (u (r + 1) - u r)‖ ≤ (((d + 1) / 2 : ℕ) : ℝ) * D
        by_cases htop : d - 1 ∈ S
        · let A : Finset ℕ := (Finset.range d).filter fun a ↦ Finset.Ico a d ⊆ S
          have hd1_mem : d - 1 ∈ A := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), fun r hr ↦ by
              have hr' := Finset.mem_Ico.mp hr
              have hreq : r = d - 1 := by omega
              rwa [hreq]⟩
          let a := A.min' ⟨d - 1, hd1_mem⟩
          have ha_mem := Finset.min'_mem A ⟨d - 1, hd1_mem⟩
          have ha_lt : a < d := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
          have ha_sub : Finset.Ico a d ⊆ S := (Finset.mem_filter.mp ha_mem).2
          have hIco_sum : ∀ m n : ℕ, m ≤ n → ∑ r ∈ Finset.Ico m n, (u (r + 1) - u r) =
              u n - u m := fun m n hmn ↦ by
            induction n, hmn using Nat.le_induction with
            | base => simp
            | succ q hmq ihq => rw [Finset.sum_Ico_succ_top hmq, ihq]; abel
          by_cases ha0 : a = 0
          · have hSeq : S = Finset.range d := Finset.Subset.antisymm hS (by
              rw [← Nat.Ico_zero_eq_range, ← ha0]; exact ha_sub)
            rw [hSeq, ← Nat.Ico_zero_eq_range, hIco_sum 0 d (by omega)]
            calc
              ‖u d - u 0‖ ≤ 1 * D := by simpa using hu 0 (by omega) d (by omega)
              _ ≤ (((d + 1) / 2 : ℕ) : ℝ) * D := by
                  refine mul_le_mul_of_nonneg_right ?_ hD
                  have hge1 : 1 ≤ (d + 1) / 2 := by dsimp [d]; omega
                  exact_mod_cast hge1
          · have ha1_notMem : a - 1 ∉ S := fun hmem ↦ by
              have hsub' : Finset.Ico (a - 1) d ⊆ S := fun r hr ↦ by
                have hr' := Finset.mem_Ico.mp hr
                by_cases hreq : r = a - 1
                · rwa [hreq]
                · exact ha_sub (Finset.mem_Ico.mpr ⟨by omega, hr'.2⟩)
              have hle := Finset.min'_le A (a - 1)
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsub'⟩)
              change a ≤ a - 1 at hle; omega
            let S₁ : Finset ℕ := S.filter (· < a - 1)
            have hS₁_sub : S₁ ⊆ Finset.range (a - 1) := fun r hr ↦
              Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
            have hdisj : Disjoint S₁ (Finset.Ico a d) := Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
              have := (Finset.mem_filter.mp hr1).2; have := (Finset.mem_Ico.mp hr2).1; omega
            have hS_union : S = S₁ ∪ Finset.Ico a d := by
              ext r; simp only [S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
              refine ⟨fun hrS ↦ ?_, ?_⟩
              · have hrd : r < d := Finset.mem_range.mp (hS hrS)
                by_cases hrlt : r < a - 1
                · exact Or.inl ⟨hrS, hrlt⟩
                · have hrne : r ≠ a - 1 := fun heq ↦ ha1_notMem (heq ▸ hrS)
                  exact Or.inr ⟨by omega, hrd⟩
              · rintro (⟨hrS, _⟩ | hrI)
                · exact hrS
                · exact ha_sub (Finset.mem_Ico.mpr hrI)
            rw [hS_union, Finset.sum_union hdisj, hIco_sum a d (by omega)]
            have hih := ih (a - 1) (by dsimp [d] at ha_lt; omega) S₁ hS₁_sub u hD
              fun x hx y hy ↦ hu x (by omega) y (by omega)
            rw [show (a - 1 + 1) / 2 = a / 2 by omega] at hih
            calc
              ‖(∑ r ∈ S₁, (u (r + 1) - u r)) + (u d - u a)‖
                ≤ ‖∑ r ∈ S₁, (u (r + 1) - u r)‖ + ‖u d - u a‖ := norm_add_le _ _
              _ ≤ ((a / 2 : ℕ) : ℝ) * D + D := add_le_add hih (hu a (by omega) d (by omega))
              _ = (((a / 2 + 1 : ℕ) : ℝ)) * D := by push_cast; ring
              _ ≤ (((d + 1) / 2 : ℕ) : ℝ) * D := mul_le_mul_of_nonneg_right
                  (by exact_mod_cast (by omega : a / 2 + 1 ≤ (d + 1) / 2)) hD
        · have hS_sub : S ⊆ Finset.range (d - 1) := fun r hr ↦ by
            have hrd := Finset.mem_range.mp (hS hr)
            have hrne : r ≠ d - 1 := fun heq ↦ htop (heq ▸ hr)
            exact Finset.mem_range.mpr (by omega)
          refine (ih (d - 1) (by dsimp [d]; omega) S hS_sub u hD
            fun x hx y hy ↦ hu x (by omega) y (by omega)).trans
            (mul_le_mul_of_nonneg_right ?_ hD)
          exact_mod_cast (by omega : (d - 1 + 1) / 2 ≤ (d + 1) / 2)

/-- **Appendix B.1 Proposition (`subsec:additional_proofs_shrinking_classical_edgewise`,
`eq:shrinking_classical_edgewise`)**: for any $k \ge 1$ and any $(d + 1)$-tuple
$v : \mathrm{Fin}(d + 1) \to E$ in a real seminormed space $E$,
$\mathrm{max\,diam}(\mathrm{sub}_k(v)) \le
\min\left\{1, \frac{\lfloor(d + 1)/2\rfloor}{k}\right\}\,\mathrm{diam}(\mathrm{range}\,v)$. -/
theorem edgewiseSubdivisionMaxDiam_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {d k : ℕ} (hk : 1 ≤ k) (v : Fin (d + 1) → E) :
    edgewiseSubdivisionMaxDiam k v ≤
      min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) * Metric.diam (Set.range v) := by
  classical
  let D : ℝ := Metric.diam (Set.range v)
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hbdd_v : Bornology.IsBounded (Set.range v) := (Set.finite_range v).isBounded
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let B : ℝ := min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) * D
  have hB_nn : 0 ≤ B := mul_nonneg (le_min zero_le_one (by positivity)) hD_nn
  rw [edgewiseSubdivisionMaxDiam_def]
  have hne_faces : ((PreAbstractSimplicialComplex.kuhnComplex d k).faces).Nonempty :=
    ⟨gridKuhnSimplexFinset (isGridKuhnSimplex_zero_revPerm hk),
      PreAbstractSimplicialComplex.gridKuhnSimplexFinset_mem_kuhnComplex _⟩
  refine csSup_le (hne_faces.image _) ?_
  rintro _ ⟨τ, hτ, rfl⟩
  obtain ⟨_, b, π, hgrid, hsub⟩ := PreAbstractSimplicialComplex.mem_kuhnComplex_iff.mp hτ
  refine Metric.diam_le_of_forall_dist_le hB_nn fun x hx y hy ↦ ?_
  obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hy
  have hle_D : dist (edgewiseVertexMap k v z₁) (edgewiseVertexMap k v z₂) ≤ 1 * D := by
    rw [one_mul, edgewiseVertexMap_apply, edgewiseVertexMap_apply]
    exact dist_comb_le_of_forall_dist_le Finset.univ Finset.univ
      (fun i _ ↦ kuhnToSimplex_nonneg z₁ i) (sum_kuhnToSimplex hk z₁)
      (fun j _ ↦ kuhnToSimplex_nonneg z₂ j) (sum_kuhnToSimplex hk z₂) v v fun i _ j _ ↦
      Metric.dist_le_diam_of_mem hbdd_v (Set.mem_range_self i) (Set.mem_range_self j)
  obtain ⟨m₁, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp (hsub hz₁)
  obtain ⟨m₂, rfl⟩ := mem_gridKuhnSimplexFinset_iff.mp (hsub hz₂)
  have hpair_bound : ∀ a b_idx : Fin (d + 1), (a : ℕ) ≤ (b_idx : ℕ) →
      dist (edgewiseVertexMap k v (gridKuhnVertex hgrid b_idx))
        (edgewiseVertexMap k v (gridKuhnVertex hgrid a)) ≤
        ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) * D := by
    intro a b_idx hab
    let w_seq : ℕ → E := fun n ↦
      if hn : n < d + 1 then edgewiseVertexMap k v (gridKuhnVertex hgrid ⟨n, hn⟩) else 0
    have htele : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → n₂ ≤ d →
        w_seq n₂ - w_seq n₁ =
          -(1 / (k : ℝ)) • ∑ q ∈ Finset.Ico n₁ n₂,
            (if hq : q < d then v (π ⟨q, hq⟩).succ - v (π ⟨q, hq⟩).castSucc else 0) := by
      intro n₁ n₂ hn12 hn2d
      induction n₂, hn12 using Nat.le_induction with
      | base => simp
      | succ q hq1 ihq =>
        have hqd : q < d := by omega
        have hstep := edgewiseVertexMap_gridKuhnVertex_succ_sub_castSucc hk v hgrid ⟨q, hqd⟩
        have h1 : (⟨q, hqd⟩ : Fin d).succ = ⟨q + 1, by omega⟩ := rfl
        have h2 : (⟨q, hqd⟩ : Fin d).castSucc = ⟨q, by omega⟩ := rfl
        have hw1 : w_seq (q + 1) =
            edgewiseVertexMap k v (gridKuhnVertex hgrid ⟨q + 1, by omega⟩) :=
          dite_eq_left (by omega)
        have hw0 : w_seq q = edgewiseVertexMap k v (gridKuhnVertex hgrid ⟨q, by omega⟩) :=
          dite_eq_left (by omega)
        have hsplit : w_seq (q + 1) - w_seq n₁ =
            (w_seq (q + 1) - w_seq q) + (w_seq q - w_seq n₁) := (sub_add_sub_cancel _ _ _).symm
        rw [hsplit, ihq (by omega), Finset.sum_Ico_succ_top hq1, smul_add, add_comm]
        congr 1
        rw [hw1, hw0, ← h1, ← h2, hstep, one_div, dite_eq_left hqd]
    have hba : edgewiseVertexMap k v (gridKuhnVertex hgrid b_idx) -
        edgewiseVertexMap k v (gridKuhnVertex hgrid a) = w_seq b_idx.1 - w_seq a.1 := by
      have hwb : w_seq b_idx.1 = edgewiseVertexMap k v (gridKuhnVertex hgrid b_idx) :=
        dite_eq_left b_idx.isLt
      have hwa : w_seq a.1 = edgewiseVertexMap k v (gridKuhnVertex hgrid a) :=
        dite_eq_left a.isLt
      rw [hwb, hwa]
    let I : Finset (Fin d) :=
      Finset.univ.filter fun q : Fin d ↦ (a : ℕ) ≤ (q : ℕ) ∧ (q : ℕ) < (b_idx : ℕ)
    have hsum_I : ∑ q ∈ Finset.Ico (a : ℕ) (b_idx : ℕ),
        (if hq : q < d then v (π ⟨q, hq⟩).succ - v (π ⟨q, hq⟩).castSucc else 0) =
        ∑ q ∈ I, (v (π q).succ - v (π q).castSucc) := by
      have hmap : Finset.Ico (a : ℕ) (b_idx : ℕ) = I.map ⟨Fin.val, Fin.val_injective⟩ := by
        ext q
        simp only [Finset.mem_Ico, Finset.mem_map, I, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk]
        exact ⟨fun hq ↦ ⟨⟨q, by have := b_idx.isLt; omega⟩, hq, rfl⟩,
          by rintro ⟨q', hq', rfl⟩; exact hq'⟩
      rw [hmap, Finset.sum_map]
      exact Finset.sum_congr rfl fun q _ ↦ by simp [q.isLt]
    let S : Finset ℕ := (I.image π).map ⟨Fin.val, Fin.val_injective⟩
    have hS_sub : S ⊆ Finset.range d := fun r hr ↦ by
      obtain ⟨r', _, rfl⟩ := Finset.mem_map.mp hr; exact Finset.mem_range.mpr r'.isLt
    let u_seq : ℕ → E := fun j ↦ if hj : j < d + 1 then v ⟨j, hj⟩ else 0
    have hsum_S : ∑ q ∈ I, (v (π q).succ - v (π q).castSucc) =
        ∑ r ∈ S, (u_seq (r + 1) - u_seq r) := by
      rw [← Finset.sum_image (f := fun r : Fin d ↦ v r.succ - v r.castSucc)
        (fun x _ y _ hxy ↦ π.injective hxy)]
      dsimp only [S]; rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Function.Embedding.coeFn_mk, u_seq, show (r : ℕ) + 1 < d + 1 by omega,
        show (r : ℕ) < d + 1 by omega, ↓reduceDIte]
      rfl
    have hu_diam : ∀ x ≤ d, ∀ y ≤ d, ‖u_seq y - u_seq x‖ ≤ D := fun x hx y hy ↦ by
      simp only [u_seq, show y < d + 1 by omega, show x < d + 1 by omega, ↓reduceDIte,
        ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hbdd_v (Set.mem_range_self _) (Set.mem_range_self _)
    rw [dist_eq_norm, hba, htele a.1 b_idx.1 hab (by have := b_idx.isLt; omega), hsum_I, hsum_S,
      neg_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc
      1 / (k : ℝ) * ‖∑ r ∈ S, (u_seq (r + 1) - u_seq r)‖
        ≤ 1 / (k : ℝ) * ((((d + 1) / 2 : ℕ) : ℝ) * D) :=
          mul_le_mul_of_nonneg_left (norm_sum_sub_succ_le d S hS_sub u_seq hD_nn hu_diam)
            (by positivity)
      _ = ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) * D := by ring
  have hle_k : dist (edgewiseVertexMap k v (gridKuhnVertex hgrid m₁))
      (edgewiseVertexMap k v (gridKuhnVertex hgrid m₂)) ≤
      ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) * D := by
    rcases le_total (m₁ : ℕ) (m₂ : ℕ) with hm12 | hm21
    · rw [dist_comm]; exact hpair_bound m₁ m₂ hm12
    · exact hpair_bound m₂ m₁ hm21
  rw [min_mul_of_nonneg _ _ hD_nn]
  exact le_min hle_D hle_k

/-- Euclidean (`EucSpace d`, $k \ge 2$) specialization of `edgewiseSubdivisionMaxDiam_le`. -/
theorem edgewiseSubdivisionMaxDiam_le_euclidean {d k : ℕ} (hk : 2 ≤ k)
    (v : Fin (d + 1) → EucSpace d) :
    edgewiseSubdivisionMaxDiam k v ≤
      min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) * Metric.diam (Set.range v) :=
  edgewiseSubdivisionMaxDiam_le (le_trans (by omega : 1 ≤ 2) hk) v

/-- Non-degenerate $d$-simplex (`Affine.Simplex ℝ (EucSpace d) d`, $k \ge 2$) specialization of
`edgewiseSubdivisionMaxDiam_le`. -/
theorem edgewiseSubdivisionMaxDiam_simplex_le {d k : ℕ} (hk : 2 ≤ k)
    (s : Affine.Simplex ℝ (EucSpace d) d) :
    sSup ((fun σ : Finset (EucSpace d) ↦ Metric.diam (σ : Set (EucSpace d))) ''
      (edgewiseSubdivisionComplex (le_trans (by omega : 1 ≤ 2) hk) s.independent).faces) ≤
      min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) * Metric.diam (Set.range s.points) := by
  rw [← edgewiseSubdivisionMaxDiam_eq_sSup_faces (le_trans (by omega : 1 ≤ 2) hk) s.independent]
  exact edgewiseSubdivisionMaxDiam_le (le_trans (by omega : 1 ≤ 2) hk) s.points

/-! ### Section 3: Optimality and Sharpness on Alternating and Non-Degenerate Simplices -/

/-- General Kuhn-edge criterion: any two cumulative grid points $z_1, z_0 \in V_{d, k}$ ($k \ge 1$)
satisfying $z_1(r) \le z_0(r) \le z_1(r) + 1$ for all $r \in \mathrm{Fin}(d)$ lie in a common grid
Kuhn $d$-simplex. -/
private theorem exists_isGridKuhnSimplex_of_le_of_le_add_one {d k : ℕ} (hk : 1 ≤ k)
    (z₁ z₀ : CumulativeGridPoint d k)
    (hle : ∀ r : Fin d, z₁.1 r ≤ z₀.1 r ∧ z₀.1 r ≤ z₁.1 r + 1) :
    ∃ (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (h : IsGridKuhnSimplex d k b π),
      z₁ ∈ gridKuhnSimplexFinset h ∧ z₀ ∈ gridKuhnSimplexFinset h := by
  let b : Fin d → ℤ := fun r ↦ min (z₁.1 r) ((k : ℤ) - 1)
  let cls : Fin d → ℤ := fun r ↦ z₁.1 r + z₀.1 r - 2 * b r
  let key : Fin d → ℤ := fun r ↦ -(cls r * ((d : ℤ) + 1) + (r : ℤ))
  let π : Equiv.Perm (Fin d) := Tuple.sort key
  have hkey_mono : Monotone (key ∘ π) := Tuple.monotone_sort key
  have hb_mono : Monotone b := fun r₁ r₂ hr ↦ min_le_min_right _ (z₁.2.1 hr)
  have hcls_cases : ∀ r : Fin d,
      (z₁.1 r = k ∧ z₀.1 r = k ∧ b r = k - 1 ∧ cls r = 2) ∨
      (z₁.1 r < k ∧ z₀.1 r = z₁.1 r + 1 ∧ b r = z₁.1 r ∧ cls r = 1) ∨
      (z₁.1 r < k ∧ z₀.1 r = z₁.1 r ∧ b r = z₁.1 r ∧ cls r = 0) := fun r ↦ by
    have hz₁_le := (z₁.2.2 r).2; have hz₀_le := (z₀.2.2 r).2; have ⟨h1, h2⟩ := hle r
    by_cases hzk : z₁.1 r = k
    · left
      have hbz : b r = (k : ℤ) - 1 := by
        dsimp only [b]; rw [hzk]; exact min_eq_right (by omega)
      exact ⟨hzk, by omega, hbz, by dsimp [cls]; rw [hzk, hbz]; omega⟩
    · have hz₁lt : z₁.1 r < k := lt_of_le_of_ne hz₁_le hzk
      have hbz : b r = z₁.1 r := min_eq_left (by omega)
      by_cases heq : z₀.1 r = z₁.1 r
      · right; right; exact ⟨hz₁lt, heq, hbz, by dsimp [cls]; omega⟩
      · right; left; exact ⟨hz₁lt, by omega, hbz, by dsimp [cls]; omega⟩
  have hcls_anti : Antitone (cls ∘ π) := fun j₁ j₂ hj ↦ by
    have hkm := hkey_mono hj; dsimp only [Function.comp_apply, key] at hkm ⊢
    have hj1_lt : ((π j₁ : ℕ) : ℤ) < (d : ℤ) + 1 :=
      by exact_mod_cast Nat.lt_succ_of_lt (π j₁).isLt
    have hj2_nn : (0 : ℤ) ≤ ((π j₂ : ℕ) : ℤ) := Nat.cast_nonneg _
    by_contra! hlt_c; have : cls (π j₁) + 1 ≤ cls (π j₂) := by omega
    nlinarith
  have hgrid : IsGridKuhnSimplex d k b π := fun m ↦ ⟨fun r₁ r₂ hr ↦ by
    simp only [kuhnVertex_apply]
    rcases eq_or_lt_of_le hr with rfl | hlt_r
    · exact le_rfl
    · rcases lt_or_eq_of_le (hb_mono hr) with hblt | hbeq
      · split_ifs <;> omega
      · have hcls_le : cls r₁ ≤ cls r₂ := by
          dsimp only [cls]; rw [hbeq]; linarith [z₁.2.1 hr, z₀.2.1 hr]
        have hsymm_gt : (π.symm r₂ : ℕ) < (π.symm r₁ : ℕ) := by
          by_contra! hle_s
          have hkm := hkey_mono (Fin.le_def.mpr hle_s)
          simp only [Function.comp_apply, π.apply_symm_apply, key] at hkm
          have hr_lt : ((r₁ : ℕ) : ℤ) < ((r₂ : ℕ) : ℤ) := by exact_mod_cast hlt_r
          nlinarith
        split_ifs <;> omega,
    fun r ↦ by
      simp only [kuhnVertex_apply]
      have hbr0 : 0 ≤ b r := le_min (z₁.2.2 r).1 (by omega)
      have hbrk : b r ≤ (k : ℤ) - 1 := min_le_right _ _
      split_ifs <;> omega⟩
  have hex_vertex : ∀ c_thr : ℤ,
      ∃ m : Fin (d + 1), ∀ j : Fin d, ((j : ℕ) < (m : ℕ) ↔ c_thr ≤ cls (π j)) := fun c_thr ↦ by
    let S_c : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ c_thr ≤ cls (π j)
    refine ⟨⟨S_c.card, Nat.lt_succ_of_le (Finset.card_le_univ S_c |>.trans_eq
      (Fintype.card_fin d))⟩, fun j ↦ ?_⟩
    have hinit : ∀ j₁ j₂ : Fin d, j₁ ≤ j₂ → j₂ ∈ S_c → j₁ ∈ S_c := fun j₁ j₂ hj hj₂ ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₁,
        (Finset.mem_filter.mp hj₂).2.trans (hcls_anti hj)⟩
    have hSc_eq : S_c = Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < S_c.card) := by
      by_cases hne : S_c.Nonempty
      · let j_max := S_c.max' hne
        have hsub_eq : S_c = Finset.univ.filter (fun i : Fin d ↦ (i : ℕ) < (j_max : ℕ) + 1) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
          exact ⟨fun hi ↦ Fin.le_def.mp (Finset.le_max' S_c i hi),
            fun hi ↦ hinit i j_max (Fin.le_def.mpr hi) (Finset.max'_mem S_c hne)⟩
        have hcard_eq : S_c.card = (j_max : ℕ) + 1 := by
          rw [hsub_eq, card_filter_val_lt (by have := j_max.isLt; omega)]
        rwa [hcard_eq]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; ext i; simp
    have hj_iff : (j : ℕ) < S_c.card ↔ j ∈ S_c := by
      have hm := Finset.ext_iff.mp hSc_eq j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact hm.symm
    exact hj_iff.trans (by simp [S_c])
  obtain ⟨m₁, hm₁⟩ := hex_vertex 2
  obtain ⟨m₂, hm₂⟩ := hex_vertex 1
  refine ⟨b, π, hgrid, mem_gridKuhnSimplexFinset_iff.mpr ⟨m₁, ?_⟩,
    mem_gridKuhnSimplexFinset_iff.mpr ⟨m₂, ?_⟩⟩
  · ext r; change kuhnVertex b π m₁ r = z₁.1 r; rw [kuhnVertex_apply]
    have hiff := hm₁ (π.symm r); rw [π.apply_symm_apply] at hiff
    rcases hcls_cases r with ⟨h1, _, h3, h4⟩ | ⟨_, _, h3, h4⟩ | ⟨_, _, h3, h4⟩ <;>
      (rw [h4] at hiff; split_ifs with hlt <;> omega)
  · ext r; change kuhnVertex b π m₂ r = z₀.1 r; rw [kuhnVertex_apply]
    have hiff := hm₂ (π.symm r); rw [π.apply_symm_apply] at hiff
    rcases hcls_cases r with ⟨_, h2, h3, h4⟩ | ⟨_, h2, h3, h4⟩ | ⟨_, h2, h3, h4⟩ <;>
      (rw [h4] at hiff; split_ifs with hlt <;> omega)

/-- Alternating collinear configuration $v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ ($d \ge 1$)
oscillating between $0$ (at even indices) and $e_1$ (at odd indices). -/
noncomputable def alternatingVertices {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) : EucSpace d :=
  if (i : ℕ) % 2 = 1 then WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) else 0

theorem alternatingVertices_def {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) :
    alternatingVertices hd i =
      if (i : ℕ) % 2 = 1 then WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) else 0 := by
  rfl

private theorem norm_e0 {d : ℕ} (hd : 1 ≤ d) :
    ‖(WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) : EucSpace d)‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) : EucSpace d)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [Pi.single_apply]
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact h1
  · linarith [norm_nonneg (WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1) : EucSpace d)]

/-- The alternating configuration `alternatingVertices hd` ($d \ge 1$) has Euclidean diameter $1$.
-/
theorem diam_range_alternatingVertices {d : ℕ} (hd : 1 ≤ d) :
    Metric.diam (Set.range (alternatingVertices hd)) = 1 := by
  let e₀ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)
  have he₀ : ‖e₀‖ = 1 := norm_e0 hd
  refine le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one ?_) ?_
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [dist_eq_norm, alternatingVertices_def, alternatingVertices_def]
    split_ifs
    · simp
    · simp only [sub_zero, norm_e0, le_refl]
    · simp only [zero_sub, norm_neg, norm_e0, le_refl]
    · simp
  · have hbdd := (Set.finite_range (alternatingVertices hd)).isBounded
    let i₀ : Fin (d + 1) := ⟨0, by omega⟩
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    have hd01 : dist (alternatingVertices hd i₁) (alternatingVertices hd i₀) = 1 := by
      rw [dist_eq_norm, alternatingVertices_def, alternatingVertices_def]
      simp [i₀, i₁]
    rw [← hd01]
    exact Metric.dist_le_diam_of_mem hbdd (Set.mem_range_self i₁) (Set.mem_range_self i₀)

/-- Exact edge witness inside $\mathcal{K}_{d, k}$ ($d \ge 1$, $k \ge 1$): there exists a grid Kuhn
$d$-simplex containing two cumulative grid points $z_1, z_0$ mapped by `alternatingVertices hd` to
vectors at distance $\min\{1, \lfloor(d + 1)/2\rfloor / k\}$. -/
private theorem exists_kuhn_edge_alternating {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ (b : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (h : IsGridKuhnSimplex d k b π)
      (z₁ z₀ : CumulativeGridPoint d k),
      z₁ ∈ gridKuhnSimplexFinset h ∧ z₀ ∈ gridKuhnSimplexFinset h ∧
      ‖edgewiseVertexMap k (alternatingVertices hd) z₁ -
          edgewiseVertexMap k (alternatingVertices hd) z₀‖ =
        min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) := by
  let β : ℕ := min k ((d + 1) / 2)
  have hβk : β ≤ k := Nat.min_le_left _ _
  have h2β : 2 * β ≤ d + 1 := by have : β ≤ (d + 1) / 2 := Nat.min_le_right _ _; omega
  let u₀ : Fin k → Fin (d + 1) := fun ℓ ↦
    if hℓ : (ℓ : ℕ) < β then ⟨2 * (ℓ : ℕ), by omega⟩ else ⟨d, by omega⟩
  let u₁ : Fin k → Fin (d + 1) := fun ℓ ↦
    if hℓ : (ℓ : ℕ) < β then ⟨2 * (ℓ : ℕ) + 1, by omega⟩ else ⟨d, by omega⟩
  let z₀ := gridPointOfTuple u₀; let z₁ := gridPointOfTuple u₁
  have hstep : ∀ r : Fin d, z₁.1 r ≤ z₀.1 r ∧ z₀.1 r ≤ z₁.1 r + 1 := fun r ↦ by
    dsimp only [z₀, z₁]
    rw [gridPointOfTuple_apply, gridPointOfTuple_apply]
    have hsub : (Finset.univ.filter fun ℓ : Fin k ↦ (u₁ ℓ : ℕ) ≤ (r : ℕ)) ⊆
        Finset.univ.filter fun ℓ : Fin k ↦ (u₀ ℓ : ℕ) ≤ (r : ℕ) := fun ℓ hℓ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, u₁, u₀] at hℓ ⊢
      split_ifs at hℓ ⊢
      · change 2 * (ℓ : ℕ) ≤ (r : ℕ); change 2 * (ℓ : ℕ) + 1 ≤ (r : ℕ) at hℓ; omega
      · exact hℓ
    have hsdiff_card : ((Finset.univ.filter fun ℓ : Fin k ↦ (u₀ ℓ : ℕ) ≤ (r : ℕ)) \
        (Finset.univ.filter fun ℓ : Fin k ↦ (u₁ ℓ : ℕ) ≤ (r : ℕ))).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
        u₀, u₁] at ha hb
      have hr_lt := r.isLt
      have ha_lt : (a : ℕ) < β := by by_contra h; simp [h] at ha; omega
      have hb_lt : (b : ℕ) < β := by by_contra h; simp [h] at hb; omega
      simp only [ha_lt, hb_lt, ↓reduceDIte] at ha hb; apply Fin.ext; omega
    have hcard_add : (Finset.univ.filter fun ℓ : Fin k ↦ (u₀ ℓ : ℕ) ≤ (r : ℕ)).card ≤
        (Finset.univ.filter fun ℓ : Fin k ↦ (u₁ ℓ : ℕ) ≤ (r : ℕ)).card + 1 := by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega
    exact ⟨by exact_mod_cast Finset.card_le_card hsub, by exact_mod_cast hcard_add⟩
  obtain ⟨b, π, hgrid, hz₁_mem, hz₀_mem⟩ :=
    exists_isGridKuhnSimplex_of_le_of_le_add_one hk z₁ z₀ hstep
  refine ⟨b, π, hgrid, z₁, z₀, hz₁_mem, hz₀_mem, ?_⟩
  rw [edgewiseVertexMap_gridPointOfTuple hk _ u₁, edgewiseVertexMap_gridPointOfTuple hk _ u₀,
    ← smul_sub, ← Finset.sum_sub_distrib]
  let e₀ : EucSpace d := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ 1)
  have hterm : ∀ ℓ : Fin k, alternatingVertices hd (u₁ ℓ) - alternatingVertices hd (u₀ ℓ) =
      if (ℓ : ℕ) < β then e₀ else 0 := fun ℓ ↦ by
    by_cases hℓ : (ℓ : ℕ) < β
    · simp only [u₁, u₀, hℓ, ↓reduceDIte, alternatingVertices_def]
      have h1 : (2 * (ℓ : ℕ) + 1) % 2 = 1 := by omega
      have h0 : (2 * (ℓ : ℕ)) % 2 = 0 := by omega
      simp [h1, h0, e₀]
    · simp [u₁, u₀, hℓ]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [card_filter_val_lt hβk, smul_smul, norm_smul, norm_e0 hd, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  dsimp only [β]
  rw [Nat.cast_min, ← div_eq_inv_mul,
    ← min_div_div_right hk_pos.le (k : ℝ) (((d + 1) / 2 : ℕ) : ℝ), div_self hk_pos.ne']

/-- **Sharpness on the alternating configuration (`eq:proof_shrinking_classical_edgewise`)**: for
every $d \ge 1$ and $k \ge 2$, `alternatingVertices hd` attains the upper bound
$\min\{1, \lfloor(d + 1)/2\rfloor / k\}\,\mathrm{diam}(\mathrm{range}\,v)$ with equality. -/
theorem edgewiseSubdivisionMaxDiam_alternatingVertices {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    edgewiseSubdivisionMaxDiam k (alternatingVertices hd) =
      min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) *
        Metric.diam (Set.range (alternatingVertices hd)) := by
  refine le_antisymm
    (edgewiseSubdivisionMaxDiam_le (E := EucSpace d) (le_trans (by omega : 1 ≤ 2) hk) _) ?_
  rw [diam_range_alternatingVertices hd, mul_one, edgewiseSubdivisionMaxDiam_def]
  obtain ⟨b, π, hgrid, z₁, z₀, hz₁, hz₀, hnorm⟩ :=
    exists_kuhn_edge_alternating (k := k) hd (le_trans (by omega : 1 ≤ 2) hk)
  let S := (PreAbstractSimplicialComplex.kuhnComplex d k).faces
  have hfin : ((fun τ : Finset (CumulativeGridPoint d k) ↦
      Metric.diam ((τ.image (edgewiseVertexMap k (alternatingVertices hd)) : Finset (EucSpace d)) :
        Set (EucSpace d))) '' S).Finite :=
    (PreAbstractSimplicialComplex.finite_faces_kuhnComplex d k).image _
  let σ := gridKuhnSimplexFinset hgrid
  have hσ_mem : σ ∈ S := PreAbstractSimplicialComplex.gridKuhnSimplexFinset_mem_kuhnComplex hgrid
  let f := edgewiseVertexMap k (alternatingVertices hd)
  have hd_le : min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ)) ≤
      Metric.diam ((σ.image f : Finset (EucSpace d)) : Set (EucSpace d)) := by
    rw [← hnorm, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (σ.image f).finite_toSet.isBounded
      (Finset.mem_image_of_mem f hz₁) (Finset.mem_image_of_mem f hz₀)
  exact hd_le.trans (le_csSup hfin.bddAbove ⟨σ, hσ_mem, rfl⟩)

/-- **Optimality over all non-degenerate $d$-simplices (`Affine.Simplex ℝ (EucSpace d) d`)**: for
every $d \ge 1$, $k \ge 2$, and every constant $C < \min\{1, \lfloor(d + 1)/2\rfloor / k\}$, there
exists an affinely independent $d$-simplex $s$ in $\mathbb{R}^d$ whose $k$-fold edgewise subdivision
satisfies $C\,\mathrm{diam}(\mathrm{range}\,s.\mathrm{points}) <
\mathrm{max\,diam}(\mathrm{sub}_k(s.\mathrm{points}))$. -/
theorem exists_simplex_gt_mul_diam_edgewiseSubdivision {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    {C : ℝ} (hC : C < min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ))) :
    ∃ s : Affine.Simplex ℝ (EucSpace d) d,
      0 < Metric.diam (Set.range s.points) ∧
      C * Metric.diam (Set.range s.points) < edgewiseSubdivisionMaxDiam k s.points := by
  let M : ℝ := min 1 ((((d + 1) / 2 : ℕ) : ℝ) / (k : ℝ))
  have hM_pos : 0 < M := lt_min zero_lt_one (div_pos (by
    exact_mod_cast (by omega : 1 ≤ (d + 1) / 2)) (by positivity))
  let Cpos : ℝ := max C 0
  have hCpos_lt : Cpos < M := max_lt hC hM_pos
  have hCpos_nn : 0 ≤ Cpos := le_max_right C 0
  let ε : ℝ := (M - Cpos) / (4 * (Cpos + 1))
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  let e : Fin d → EucSpace d := fun j ↦ WithLp.toLp 2 (Pi.single j 1)
  let v_std : Fin (d + 1) → EucSpace d := Fin.cons 0 e
  let v_alt : Fin (d + 1) → EucSpace d := alternatingVertices hd
  let v_ε : Fin (d + 1) → EucSpace d := fun i ↦ v_alt i + ε • v_std i
  have hv_std_norm : ∀ i : Fin (d + 1), ‖v_std i‖ ≤ 1 := fun i ↦ by
    cases i using Fin.cases with
    | zero => simp [v_std]
    | succ j =>
      dsimp only [v_std]; rw [Fin.cons_succ]
      have hsq : ‖e j‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [e, Pi.single_apply]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact h1.le
      · linarith [norm_nonneg (e j)]
  have hv_aff : AffineIndependent ℝ v_ε := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v_ε 0]
    let eqv : {x : Fin (d + 1) // x ≠ 0} ≃ Fin d :=
      { toFun := fun x ↦ x.1.pred x.2
        invFun := fun j ↦ ⟨j.succ, Fin.succ_ne_zero j⟩
        left_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 x.2)
        right_inv := fun j ↦ Fin.pred_succ j }
    rw [← linearIndependent_equiv eqv.symm, Fintype.linearIndependent_iff]
    intro g hg
    have hv0 : v_ε 0 = 0 := by simp [v_ε, v_alt, v_std, alternatingVertices_def]
    have hg' : ∑ j : Fin d, g j • (v_alt j.succ + ε • e j) = 0 := by
      simpa [eqv, vsub_eq_sub, hv0, v_ε, v_std] using hg
    have hg_other : ∀ j : Fin d, j ≠ ⟨0, hd⟩ → g j = 0 := fun j hj0 ↦ by
      have hcoord := congrFun (congrArg WithLp.ofLp hg') j
      simp only [WithLp.ofLp_zero, Pi.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hcoord
      have halt_j : ∀ m : Fin d, (WithLp.ofLp (v_alt m.succ)) j = 0 := fun m ↦ by
        dsimp only [v_alt]; rw [alternatingVertices_def]
        split_ifs
        · simp [Pi.single_eq_of_ne hj0]
        · simp
      simp_rw [halt_j, zero_add] at hcoord
      rw [Finset.sum_eq_single j
        (fun m _ hmj ↦ by simp [e, Pi.single_eq_of_ne (Ne.symm hmj)])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)] at hcoord
      simp only [e, Pi.single_eq_same, mul_one] at hcoord
      exact (mul_eq_zero.mp hcoord).resolve_right hε_pos.ne'
    intro j
    by_cases hj0 : j = ⟨0, hd⟩
    · subst hj0
      rw [Finset.sum_eq_single ⟨0, hd⟩
        (fun m _ hm ↦ by rw [hg_other m hm, zero_smul])
        (fun h0 ↦ (h0 (Finset.mem_univ _)).elim)] at hg'
      have hcoord := congrFun (congrArg WithLp.ofLp hg') ⟨0, hd⟩
      have hsucc1 : ((⟨0, hd⟩ : Fin d).succ : ℕ) % 2 = 1 := rfl
      simp only [v_alt, alternatingVertices_def, hsucc1, ↓reduceIte, e, WithLp.ofLp_zero,
        WithLp.ofLp_smul, WithLp.ofLp_add, Pi.zero_apply, Pi.smul_apply,
        Pi.add_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hcoord
      nlinarith
    · exact hg_other j hj0
  let s : Affine.Simplex ℝ (EucSpace d) d := ⟨v_ε, hv_aff⟩
  have hbdd_s := (Set.finite_range s.points).isBounded
  have hdiam_ge1 : 1 ≤ Metric.diam (Set.range s.points) := by
    let i₀ : Fin (d + 1) := ⟨0, by omega⟩; let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    have hv0 : s.points i₀ = 0 := by simp [s, v_ε, v_alt, v_std, i₀, alternatingVertices_def]
    have hv1 : s.points i₁ = (1 + ε) • e ⟨0, hd⟩ := by
      have h1_succ : i₁ = (⟨0, hd⟩ : Fin d).succ := by ext; rfl
      have hs1 : s.points i₁ = v_alt i₁ + ε • v_std i₁ := rfl
      have halt1 : v_alt i₁ = e ⟨0, hd⟩ := by
        simp [v_alt, alternatingVertices_def, i₁, e]
      have hstd1 : v_std i₁ = e ⟨0, hd⟩ := by
        rw [h1_succ]; dsimp only [v_std]; rw [Fin.cons_succ]
      rw [hs1, halt1, hstd1]; module
    have hd01 : (1 : ℝ) ≤ dist (s.points i₁) (s.points i₀) := by
      rw [dist_eq_norm, hv0, hv1, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by linarith), norm_e0 hd, mul_one]; linarith
    exact hd01.trans (Metric.dist_le_diam_of_mem hbdd_s (Set.mem_range_self i₁)
      (Set.mem_range_self i₀))
  have hdiam_le : Metric.diam (Set.range s.points) ≤ 1 + 2 * ε := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hdiff : s.points i - s.points j = (v_alt i - v_alt j) + (ε • v_std i - ε • v_std j) := by
      dsimp only [s, v_ε]; abel
    rw [dist_eq_norm, hdiff]
    have halt_le : ‖v_alt i - v_alt j‖ ≤ 1 := by
      rw [← dist_eq_norm, ← diam_range_alternatingVertices hd]
      exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
        (Set.mem_range_self i) (Set.mem_range_self j)
    have hstd : ∀ m, ‖ε • v_std m‖ ≤ ε := fun m ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      exact mul_le_of_le_one_right hε_pos.le (hv_std_norm m)
    linarith [norm_add_le (v_alt i - v_alt j) (ε • v_std i - ε • v_std j),
      norm_sub_le (ε • v_std i) (ε • v_std j), hstd i, hstd j]
  obtain ⟨b, π, hgrid, z₁, z₀, hz₁, hz₀, hnorm_alt⟩ :=
    exists_kuhn_edge_alternating (k := k) hd (by omega)
  have hsub_ge : M - 2 * ε ≤ edgewiseSubdivisionMaxDiam k s.points := by
    let δ_vec : CumulativeGridPoint d k → EucSpace d :=
      fun z ↦ ∑ i : Fin (d + 1), kuhnToSimplex z i • (ε • v_std i)
    have hmap_split : ∀ z, edgewiseVertexMap k s.points z =
        edgewiseVertexMap k v_alt z + δ_vec z := fun z ↦ by
      simp only [edgewiseVertexMap_apply, s, v_ε, smul_add, Finset.sum_add_distrib, δ_vec]
    have hδ_norm : ∀ z, ‖δ_vec z‖ ≤ ε := fun z ↦ by
      calc
        ‖δ_vec z‖ ≤ ∑ i, ‖kuhnToSimplex z i • (ε • v_std i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, kuhnToSimplex z i * ε := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (kuhnToSimplex_nonneg z i)]
            refine mul_le_mul_of_nonneg_left ?_ (kuhnToSimplex_nonneg z i)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
            exact mul_le_of_le_one_right hε_pos.le (hv_std_norm i)
        _ = ε := by rw [← Finset.sum_mul, sum_kuhnToSimplex (by omega) z, one_mul]
    have hdecomp : edgewiseVertexMap k v_alt z₁ - edgewiseVertexMap k v_alt z₀ =
        (edgewiseVertexMap k s.points z₁ - edgewiseVertexMap k s.points z₀) +
          (δ_vec z₀ - δ_vec z₁) := by
      rw [hmap_split z₁, hmap_split z₀]; abel
    have hdist_ge : M - 2 * ε ≤
        dist (edgewiseVertexMap k s.points z₁) (edgewiseVertexMap k s.points z₀) := by
      have htri : M ≤ ‖edgewiseVertexMap k s.points z₁ - edgewiseVertexMap k s.points z₀‖ +
          ‖δ_vec z₀‖ + ‖δ_vec z₁‖ := by
        have hM_alt : M =
            ‖edgewiseVertexMap k v_alt z₁ - edgewiseVertexMap k v_alt z₀‖ := hnorm_alt.symm
        rw [hM_alt, hdecomp]
        exact (norm_add_le _ _).trans (by
          linarith [norm_sub_le (δ_vec z₀) (δ_vec z₁)])
      rw [dist_eq_norm]
      linarith [hδ_norm z₀, hδ_norm z₁]
    rw [edgewiseSubdivisionMaxDiam_def]
    let S := (PreAbstractSimplicialComplex.kuhnComplex d k).faces
    have hfin : ((fun τ : Finset (CumulativeGridPoint d k) ↦
        Metric.diam ((τ.image (edgewiseVertexMap k s.points) : Finset (EucSpace d)) :
          Set (EucSpace d))) '' S).Finite :=
      (PreAbstractSimplicialComplex.finite_faces_kuhnComplex d k).image _
    let σ := gridKuhnSimplexFinset hgrid
    let f := edgewiseVertexMap k s.points
    have hd_le := Metric.dist_le_diam_of_mem (σ.image f).finite_toSet.isBounded
      (Finset.mem_image_of_mem f hz₁) (Finset.mem_image_of_mem f hz₀)
    exact (hdist_ge.trans hd_le).trans (le_csSup hfin.bddAbove
      ⟨σ, PreAbstractSimplicialComplex.gridKuhnSimplexFinset_mem_kuhnComplex hgrid, rfl⟩)
  have hC_mul : C * Metric.diam (Set.range s.points) ≤ Cpos * (1 + 2 * ε) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) Metric.diam_nonneg).trans
      (mul_le_mul_of_nonneg_left hdiam_le hCpos_nn)
  have hgap : Cpos * (1 + 2 * ε) < M - 2 * ε := by
    have hden : (4 * (Cpos + 1) : ℝ) ≠ 0 := by positivity
    have hcalc : Cpos * (1 + 2 * ε) + 2 * ε = (M + Cpos) / 2 := by
      dsimp only [ε]; field_simp; ring
    linarith
  exact ⟨s, by linarith, by linarith⟩


end Papers.arxiv_2606_25854
