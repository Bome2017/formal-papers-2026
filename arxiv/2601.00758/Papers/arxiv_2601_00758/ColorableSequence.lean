module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Oleg Pikhurko, Mingyuan Rong,
   Shumin Sun, "Rational codegree Turán density of hypergraphs", arXiv:2601.00758,
   https://arxiv.org/abs/2601.00758. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00758.Defs

/-!
# Non-`r`-Colorable Hypergraph Sequence and Codegree Turán Density

Formalization of Section 3 of Jun Gao, Oleg Pikhurko, Mingyuan Rong, and Shumin Sun, *Rational
codegree Turán density of hypergraphs* (`arXiv:2601.00758`), under standard Lean axioms:

1. **Keevash–Zhao colorability lower bound**: every non-`r`-colorable `k`-uniform hypergraph `F`
   (`2 ≤ k`, `1 ≤ r`) satisfies `(r - 1) / r ≤ γ(F)` via the balanced non-monochromatic `r`-partite
   construction `nonMonoPartite`.
2. **Non-`r`-colorability of `F_r^k`**: for `2 ≤ k` and `1 ≤ r`, `iteratedColorHypergraph k _ r`
   is not `r`-colorable.
3. **Codegree Turán density of `F_2^k` and `F_r^k`**: `γ(F_2^k) = 1 / 2` for `2 ≤ k`, and
   `γ(F_r^k) = (r - 1) / r` for `3 ≤ k` and `1 ≤ r`.

## Main declarations

- `Papers.arxiv_2601_00758.keevashZhao_prop`
- `Papers.arxiv_2601_00758.not_isColorable_iteratedColorHypergraph`
- `Papers.arxiv_2601_00758.gamma_F2`
- `Papers.arxiv_2601_00758.iteratedColorHypergraph_spec`

## Source correspondence

All references are to `main.tex` (`arXiv:2601.00758`):

- Proposition (`ob:KZ`, `main.tex:452-453`): `keevashZhao_prop`.
- Claim (`cl:gammaF2`, `main.tex:492-494`): `gamma_F2`.
- Theorem (`thm:F_r`, `main.tex:485-487`): `not_isColorable_iteratedColorHypergraph`,
  `iteratedColorHypergraph_spec`.

## Formalization Notes

None.
-/

public section

open Finset Filter TauCeti.UniformHypergraph

namespace Papers.arxiv_2601_00758

/-! ### 1. Keevash–Zhao Colorability Lower Bound -/

section KeevashZhao

private lemma isColorable_nonMonoPartite (k : ℕ) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (nonMonoPartite k r n).IsColorable r := by
  rw [isColorable_iff]
  refine ⟨fun v ↦ ⟨v.val % r, Nat.mod_lt v.val hr⟩, fun e he ↦ ?_⟩
  rcases (mem_edges_nonMonoPartite_iff.mp he).2 with ⟨x, hx, y, hy, hne⟩
  refine ⟨x, hx, y, hy, fun hEq ↦ hne ?_⟩
  exact congrArg Fin.val hEq

private lemma card_filter_mod_eq_le (n r q : ℕ) :
    #((univ : Finset (Fin n)).filter fun v ↦ v.val % r = q) ≤ n / r + 1 := by
  rw [← card_range (n / r + 1)]
  refine card_le_card_of_injOn (fun v ↦ v.val / r) (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ hEq ↦ ?_)
  · rw [mem_coe, mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt v.isLt))
  · have hq₁ : v₁.val % r = q := (mem_filter.mp (mem_coe.mp hv₁)).2
    have hq₂ : v₂.val % r = q := (mem_filter.mp (mem_coe.mp hv₂)).2
    have hval : v₁.val = v₂.val := by
      calc v₁.val = r * (v₁.val / r) + v₁.val % r := (Nat.div_add_mod v₁.val r).symm
        _ = r * (v₂.val / r) + v₂.val % r := by dsimp only at hEq; rw [hEq, hq₁, hq₂]
        _ = v₂.val := Nat.div_add_mod v₂.val r
    exact Fin.ext hval

private lemma minCodegree_nonMonoPartite_ge {k r n : ℕ} (hk : 2 ≤ k)
    (hkn : k - 1 ≤ n) :
    n - max (n / r + 1) (k - 1) ≤ (nonMonoPartite k r n).minCodegree := by
  refine (le_minCodegree_iff (by simpa using hkn)).mpr fun S hS ↦ ?_
  rw [← (nonMonoPartite k r n).card_neighborhood_eq_codegree (by omega) hS]
  by_cases hdiff : ∃ x ∈ S, ∃ y ∈ S, x.val % r ≠ y.val % r
  · rcases hdiff with ⟨x, hx, y, hy, hxy⟩
    have hsub : univ \ S ⊆ (nonMonoPartite k r n).neighborhood S := by
      intro v hv
      rcases mem_sdiff.mp hv with ⟨_, hvS⟩
      refine ((nonMonoPartite k r n).mem_neighborhood_iff_insert (by omega) hS).mpr ⟨hvS, ?_⟩
      refine mem_edges_nonMonoPartite_iff.mpr ⟨?_, x, mem_insert_of_mem hx,
        y, mem_insert_of_mem hy, hxy⟩
      rw [card_insert_of_notMem hvS, hS]
      omega
    have hcard : n - (k - 1) ≤ #((nonMonoPartite k r n).neighborhood S) := by
      calc n - (k - 1) = #(univ \ S) := by rw [card_sdiff_of_subset (subset_univ S), card_univ,
            Fintype.card_fin, hS]
        _ ≤ #((nonMonoPartite k r n).neighborhood S) := card_le_card hsub
    have hle : n - max (n / r + 1) (k - 1) ≤ n - (k - 1) :=
      Nat.sub_le_sub_left (le_max_right _ _) n
    exact hle.trans hcard
  · push Not at hdiff
    have hSne : S.Nonempty := card_pos.mp (by omega)
    rcases hSne with ⟨s₀, hs₀⟩
    let q := s₀.val % r
    have hsub : ((univ : Finset (Fin n)).filter fun v ↦ v.val % r ≠ q) ⊆
        (nonMonoPartite k r n).neighborhood S := by
      intro v hv
      have hvq : v.val % r ≠ q := (mem_filter.mp hv).2
      have hvS : v ∉ S := fun hvS ↦ hvq (hdiff v hvS s₀ hs₀)
      refine ((nonMonoPartite k r n).mem_neighborhood_iff_insert (by omega) hS).mpr ⟨hvS, ?_⟩
      refine mem_edges_nonMonoPartite_iff.mpr ⟨?_, v, mem_insert_self v S,
        s₀, mem_insert_of_mem hs₀, hvq⟩
      rw [card_insert_of_notMem hvS, hS]
      omega
    have hdisj : Disjoint ((univ : Finset (Fin n)).filter fun v ↦ v.val % r ≠ q)
        ((univ : Finset (Fin n)).filter fun v ↦ v.val % r = q) :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
    have hunion : ((univ : Finset (Fin n)).filter fun v ↦ v.val % r ≠ q) ∪
        ((univ : Finset (Fin n)).filter fun v ↦ v.val % r = q) = univ := by
      ext v
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have hpart : #((univ : Finset (Fin n)).filter fun v ↦ v.val % r ≠ q) +
        #((univ : Finset (Fin n)).filter fun v ↦ v.val % r = q) = n := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have hmod := card_filter_mod_eq_le n r q
    have hcard : n - (n / r + 1) ≤ #((nonMonoPartite k r n).neighborhood S) := by
      have h1 : n - (n / r + 1) ≤
          #((univ : Finset (Fin n)).filter fun v ↦ v.val % r ≠ q) := by omega
      exact h1.trans (card_le_card hsub)
    have hle : n - max (n / r + 1) (k - 1) ≤ n - (n / r + 1) :=
      Nat.sub_le_sub_left (le_max_left _ _) n
    exact hle.trans hcard

/-- **Keevash–Zhao colorability lower bound**: every non-`r`-colorable `k`-uniform hypergraph `F`
(`2 ≤ k`, `1 ≤ r`) satisfies `(r - 1) / r ≤ singleMinCodegreeTuranDensity F`. -/
theorem keevashZhao_prop {k r : ℕ} {V : Type*} [Fintype V]
    (hk : 2 ≤ k) (hr : 1 ≤ r) {F : TauCeti.UniformHypergraph k V}
    (hnot : ¬ F.IsColorable r) :
    ((r : ℝ) - 1) / (r : ℝ) ≤ singleMinCodegreeTuranDensity F := by
  classical
  let φ := Fintype.equivFin V
  let F' : TauCeti.UniformHypergraph k (Fin (Fintype.card V)) := F.mapEquiv φ
  have hiso : F.IsIso F' := isIso_iff.mpr ⟨F.isoMapEquiv φ⟩
  have hnot' : ¬ F'.IsColorable r := fun hc ↦ hnot ((IsColorable.congr hiso r).mpr hc)
  rw [singleMinCodegreeTuranDensity_congr hiso, ← minCodegreeTuranDensity_singleton_eq F']
  refine le_minCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
  let N : ℕ := max (r * k) (Nat.ceil (1 / ε) + 1)
  refine (eventually_ge_atTop N).frequently.mono fun n hn ↦ ?_
  refine ⟨nonMonoPartite k r n, isFree_singleton_iff.mpr fun hemb ↦ ?_, ?_⟩
  · exact hnot' ((isColorable_nonMonoPartite k hr n).of_embeds hemb)
  · have hrk : r * k ≤ n := le_trans (le_max_left _ _) hn
    have hkn : k - 1 ≤ n := by
      have hk_le : k ≤ r * k := Nat.le_mul_of_pos_left k hr
      omega
    have hk_div : k - 1 ≤ n / r + 1 := by
      have hk_le : k ≤ n / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using hrk)
      omega
    have hmin_nat : n - (n / r + 1) ≤ (nonMonoPartite k r n).minCodegree := by
      have hmax : max (n / r + 1) (k - 1) = n / r + 1 := max_eq_left hk_div
      have h := minCodegree_nonMonoPartite_ge (r := r) hk hkn
      rwa [hmax] at h
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hdiv_real : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le n r)
    have h1_le_eps : (1 : ℝ) ≤ ε * (n : ℝ) := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hN2 : Nat.ceil (1 / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
      have hle : 1 / ε ≤ (n : ℝ) :=
        hceil.trans (by exact_mod_cast (by omega : Nat.ceil (1 / ε) ≤ n))
      linarith [(div_le_iff₀ hε).mp hle]
    have hsub_real : (n : ℝ) - ((n / r + 1 : ℕ) : ℝ) ≤ ((n - (n / r + 1) : ℕ) : ℝ) := by
      rcases le_or_gt (n / r + 1) n with hle | hlt
      · rw [Nat.cast_sub hle]
      · have hlt' : (n : ℝ) < ((n / r + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        have hzero : 0 ≤ ((n - (n / r + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    have hmin_real : ((n - (n / r + 1) : ℕ) : ℝ) ≤ ((nonMonoPartite k r n).minCodegree : ℝ) := by
      exact_mod_cast hmin_nat
    have hcoeff : (((r : ℝ) - 1) / (r : ℝ) - ε) * (n : ℝ) =
        (n : ℝ) - (n : ℝ) / (r : ℝ) - ε * (n : ℝ) := by
      field_simp
    rw [hcoeff]
    have hcast : ((n / r + 1 : ℕ) : ℝ) = ((n / r : ℕ) : ℝ) + 1 := by push_cast; ring
    linarith

end KeevashZhao

/-! ### 2. Non-`r`-Colorability of `F_r^k` -/

section NonColorable

private lemma not_isColorable_iteratedColorHypergraph_succ {k : ℕ} (hk : 2 ≤ k) :
    ∀ r : ℕ, ¬ (iteratedColorHypergraph k (by omega) (r + 1)).IsColorable (r + 1)
  | 0 => by
      rw [isColorable_iff]
      rintro ⟨f, hf⟩
      let g : Fin k → Fin 1 := f
      have hf1 : ∀ e : Finset (Fin k), e ∈ (complete k (Fin k)).edges →
          ∃ u ∈ e, ∃ v ∈ e, g u ≠ g v := fun e he ↦ by
        have he' : e ∈ (iteratedColorHypergraph k (by omega) (0 + 1)).edges := by
          change e ∈ (iteratedColorHypergraph k (by omega) 1).edges
          rw [iteratedColorHypergraph_one]
          exact he
        exact hf e he'
      rcases hf1 Finset.univ (mem_edges_complete.mpr (by simp)) with ⟨u, _, v, _, hne⟩
      exact hne (Subsingleton.elim (g u) (g v))
  | r + 1 => by
      have ih := not_isColorable_iteratedColorHypergraph_succ hk r
      rw [isColorable_iff]
      rintro ⟨f, hf⟩
      let s : ℕ := (r + 2) * (k - 2) + 1
      let g : Fin s → Fin (r + 2) := fun x ↦ f (Sum.inl x)
      have hsum : ∑ c : Fin (r + 2), #((univ : Finset (Fin s)).filter fun x ↦ g x = c) = s := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := g) (s := (univ : Finset (Fin s))) (t := (univ : Finset (Fin (r + 2))))
          (fun _ _ ↦ mem_univ _)
        simpa [card_univ, Fintype.card_fin] using hfib.symm
      have hex : ∃ c₀ : Fin (r + 2),
          k - 1 ≤ #((univ : Finset (Fin s)).filter fun x ↦ g x = c₀) := by
        by_contra hnone
        push Not at hnone
        have hle : ∑ c : Fin (r + 2), #((univ : Finset (Fin s)).filter fun x ↦ g x = c) ≤
            (r + 2) * (k - 2) := by
          calc ∑ c : Fin (r + 2), #((univ : Finset (Fin s)).filter fun x ↦ g x = c)
              ≤ ∑ _c : Fin (r + 2), (k - 2) := sum_le_sum fun c _ ↦ by
                  have := hnone c; omega
            _ = (r + 2) * (k - 2) := by simp
        omega
      rcases hex with ⟨c₀, hc₀⟩
      obtain ⟨X₀, hX₀sub, hX₀card⟩ := exists_subset_card_eq hc₀
      let X : {X : Finset (Fin s) // #X = k - 1} := ⟨X₀, hX₀card⟩
      have hXcol : ∀ x ∈ X.1, f (Sum.inl x) = c₀ := fun x hx ↦
        (mem_filter.mp (hX₀sub hx)).2
      have hnotc : ∀ v : IteratedColorVertex k (r + 1), f (Sum.inr (X, v)) ≠ c₀ := by
        intro v hv
        let e : Finset (IteratedColorVertex k (r + 2)) :=
          insert (Sum.inr (X, v)) (X.1.map Function.Embedding.inl)
        have he : e ∈ (iteratedColorHypergraph k (by omega) (r + 2)).edges :=
          mem_edges_iteratedColorHypergraph_add_two k (by omega) r |>.mpr
            (Or.inl ⟨X, v, rfl⟩)
        rcases hf e he with ⟨u, hu, w, hw, hne⟩
        have hcol_e : ∀ z ∈ e, f z = c₀ := fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | hzX
          · exact hv
          · rcases Finset.mem_map.mp hzX with ⟨x, hx, rfl⟩
            exact hXcol x hx
        exact hne ((hcol_e u hu).trans (hcol_e w hw).symm)
      let skipColor (c : Fin (r + 2)) : Fin (r + 1) :=
        ⟨if c.val < c₀.val then c.val else c.val - 1, by
          have := c.isLt
          have := c₀.isLt
          split_ifs <;> omega⟩
      refine ih (isColorable_iff.mpr ⟨fun v ↦ skipColor (f (Sum.inr (X, v))), fun e₀ he₀ ↦ ?_⟩)
      let e : Finset (IteratedColorVertex k (r + 2)) := e₀.map (iteratedColorInr k r X)
      have he : e ∈ (iteratedColorHypergraph k (by omega) (r + 2)).edges :=
        mem_edges_iteratedColorHypergraph_add_two k (by omega) r |>.mpr
          (Or.inr ⟨X, e₀, he₀, rfl⟩)
      rcases hf e he with ⟨u, hu, w, hw, hne⟩
      rcases Finset.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_map.mp hw with ⟨w₀, hw₀, rfl⟩
      refine ⟨u₀, hu₀, w₀, hw₀, fun hEq ↦ hne ?_⟩
      change f (Sum.inr (X, u₀)) = f (Sum.inr (X, w₀))
      have hEq' : skipColor (f (Sum.inr (X, u₀))) = skipColor (f (Sum.inr (X, w₀))) := hEq
      have hu_ne : (f (Sum.inr (X, u₀))).val ≠ c₀.val := fun h ↦ hnotc u₀ (Fin.ext h)
      have hw_ne : (f (Sum.inr (X, w₀))).val ≠ c₀.val := fun h ↦ hnotc w₀ (Fin.ext h)
      have hval : (skipColor (f (Sum.inr (X, u₀)))).val =
          (skipColor (f (Sum.inr (X, w₀)))).val := congrArg Fin.val hEq'
      dsimp only [skipColor] at hval
      apply Fin.ext
      split_ifs at hval <;> omega

/-- For all `2 ≤ k` and `1 ≤ r`, the hypergraph `F_r^k` (`iteratedColorHypergraph k _ r`) is
not `r`-colorable. -/
theorem not_isColorable_iteratedColorHypergraph {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ¬ (iteratedColorHypergraph k (by omega) r).IsColorable r := by
  rcases r with _ | r
  · omega
  exact not_isColorable_iteratedColorHypergraph_succ hk r

end NonColorable

/-! ### 3. Greedy Neighborhood Embedding and `γ(F_2^k) = 1 / 2` -/

section GreedyAndF2

private lemma greedy_embeds_neighborhood {k n m : ℕ} (hn : 0 < n)
    (H : TauCeti.UniformHypergraph k (Fin n)) {W : Type*} [Fintype W]
    (G : TauCeti.UniformHypergraph k W) (S₀ : Finset (Fin n)) (X : ℕ → Finset (Fin n))
    (hstep : ∀ i < m, ∀ used : Finset (Fin n), #used ≤ #S₀ + i * Fintype.card W →
      G.Embeds (H.restrict (H.neighborhood (X i) \ used))) :
    ∀ l ≤ m, ∃ g : ℕ → W → Fin n,
      (∀ i < l, G.IsEmbed H (g i)) ∧
      (∀ i < l, ∀ w : W, g i w ∈ H.neighborhood (X i) \ S₀) ∧
      (∀ i < l, ∀ j < l, i ≠ j → ∀ w₁ w₂ : W, g i w₁ ≠ g j w₂)
  | 0, _ => ⟨fun _ _ ↦ ⟨0, hn⟩, by simp, by simp, by simp⟩
  | l + 1, hlm => by
      obtain ⟨g, hg_emb, hg_mem, hg_disj⟩ :=
        greedy_embeds_neighborhood hn H G S₀ X hstep l (Nat.le_of_succ_le hlm)
      let used : Finset (Fin n) :=
        S₀ ∪ (Finset.range l).biUnion fun i ↦ (univ : Finset W).image (g i)
      have hused : #used ≤ #S₀ + l * Fintype.card W := by
        calc #used ≤ #S₀ + #((Finset.range l).biUnion fun i ↦ (univ : Finset W).image (g i)) :=
              card_union_le _ _
          _ ≤ #S₀ + ∑ i ∈ Finset.range l, #((univ : Finset W).image (g i)) :=
              Nat.add_le_add_left card_biUnion_le _
          _ ≤ #S₀ + ∑ _i ∈ Finset.range l, Fintype.card W :=
              Nat.add_le_add_left (sum_le_sum fun _ _ ↦ card_image_le.trans_eq (by simp)) _
          _ = #S₀ + l * Fintype.card W := by simp
      have hemb := hstep l hlm used hused
      rcases embeds_iff.mp hemb with ⟨f_l, hf_l⟩
      let g' : ℕ → W → Fin n := fun i ↦ if i = l then Subtype.val ∘ f_l else g i
      refine ⟨g', fun i hi ↦ ?_, fun i hi w ↦ ?_, fun i hi j hj hij w₁ w₂ ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
        · simp only [g', hil.ne, ↓reduceIte]
          exact hg_emb i hil
        · simp only [g', ↓reduceIte]
          exact (H.isInducedEmbed_restrict (H.neighborhood (X i) \ used)).isEmbed.comp hf_l
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl
        · simp only [g', hil.ne, ↓reduceIte]
          exact hg_mem i hil w
        · simp only [g', ↓reduceIte, Function.comp_apply]
          have hfmem := (f_l w).2
          rw [Finset.mem_sdiff] at hfmem ⊢
          exact ⟨hfmem.1, fun hS₀ ↦ hfmem.2 (mem_union_left _ hS₀)⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hil | rfl <;>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjl | rfl
        · simp only [g', hil.ne, hjl.ne, ↓reduceIte]
          exact hg_disj i hil j hjl hij w₁ w₂
        · simp only [g', hil.ne, ↓reduceIte, Function.comp_apply]
          intro hEq
          have hmem_l : (f_l w₂).1 ∈ H.neighborhood (X j) \ used := (f_l w₂).2
          have hmem_i : g i w₁ ∈ used := mem_union_right _ (mem_biUnion.mpr ⟨i, mem_range.mpr hil,
            mem_image_of_mem _ (mem_univ w₁)⟩)
          exact (Finset.mem_sdiff.mp hmem_l).2 (hEq ▸ hmem_i)
        · simp only [g', hjl.ne, ↓reduceIte, Function.comp_apply]
          intro hEq
          have hmem_l : (f_l w₁).1 ∈ H.neighborhood (X i) \ used := (f_l w₁).2
          have hmem_j : g j w₂ ∈ used := mem_union_right _ (mem_biUnion.mpr ⟨j, mem_range.mpr hjl,
            mem_image_of_mem _ (mem_univ w₂)⟩)
          exact (Finset.mem_sdiff.mp hmem_l).2 (hEq.symm ▸ hmem_j)
        · exact absurd rfl hij

private lemma embeds_iteratedColorHypergraph_step {k : ℕ} (hk : 1 ≤ k) (r n : ℕ)
    (H : TauCeti.UniformHypergraph k (Fin n))
    (fS : Fin ((r + 2) * (k - 2) + 1) ↪ Fin n)
    (g : {X : Finset (Fin ((r + 2) * (k - 2) + 1)) // #X = k - 1} →
      IteratedColorVertex k (r + 1) → Fin n)
    (hg_emb : ∀ X, (iteratedColorHypergraph k hk (r + 1)).IsEmbed H (g X))
    (hg_nbd : ∀ X v, g X v ∈ H.neighborhood (X.1.map fS))
    (hg_disjS : ∀ X v, g X v ∉ (univ : Finset (Fin ((r + 2) * (k - 2) + 1))).map fS)
    (hg_disj : ∀ X₁ X₂, X₁ ≠ X₂ → ∀ v₁ v₂, g X₁ v₁ ≠ g X₂ v₂) :
    (iteratedColorHypergraph k hk (r + 2)).Embeds H := by
  let f : IteratedColorVertex k (r + 2) → Fin n := Sum.elim fS fun p ↦ g p.1 p.2
  refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨fun a b hEq ↦ ?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩
  · rcases a with x₁ | ⟨X₁, v₁⟩ <;> rcases b with x₂ | ⟨X₂, v₂⟩
    · exact congrArg Sum.inl (fS.injective hEq)
    · exact absurd (Finset.mem_map.mpr ⟨x₁, mem_univ x₁, hEq⟩) (hg_disjS X₂ v₂)
    · exact absurd (Finset.mem_map.mpr ⟨x₂, mem_univ x₂, hEq.symm⟩) (hg_disjS X₁ v₁)
    · have hX : X₁ = X₂ := by
        by_contra hne
        exact hg_disj X₁ X₂ hne v₁ v₂ hEq
      subst hX
      have hv : v₁ = v₂ := (isEmbed_iff.mp (hg_emb X₁)).1 hEq
      subst hv
      rfl
  · rcases (mem_edges_iteratedColorHypergraph_add_two k hk r).mp he with
        ⟨X, v, rfl⟩ | ⟨X, e₀, he₀, rfl⟩
    · let v₀ : IteratedColorVertex k (r + 2) := Sum.inr (X, v)
      let inlEmb : Fin ((r + 2) * (k - 2) + 1) ↪ IteratedColorVertex k (r + 2) :=
        Function.Embedding.inl
      have himg : (insert v₀ (X.1.map inlEmb)).image f = insert (g X v) (X.1.map fS) := by
        rw [Finset.image_insert, Finset.map_eq_image, Finset.image_image, Finset.map_eq_image]
        rfl
      change (insert v₀ (X.1.map inlEmb)).image f ∈ H.edges
      rw [himg]
      have hcard : #(X.1.map fS) = k - 1 := by rw [card_map, X.2]
      exact ((H.mem_neighborhood_iff_insert hk hcard).mp (hg_nbd X v)).2
    · have himg : (e₀.map (iteratedColorInr k r X)).image f = e₀.image (g X) := by
        rw [Finset.map_eq_image, Finset.image_image]
        rfl
      rw [himg]
      exact (isHom_iff.mp (isEmbed_iff.mp (hg_emb X)).2) e₀ he₀

private lemma embeds_complete_restrict_of_card {k n : ℕ} (hk : 2 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) (A : Finset (Fin n))
    (hA1 : k - 1 ≤ #A) (hA2 : n < H.minCodegree + #A) :
    (complete k (Fin k)).Embeds (H.restrict A) := by
  obtain ⟨Y, hYA, hYcard⟩ := exists_subset_card_eq hA1
  have hnbd : H.minCodegree ≤ #(H.neighborhood Y) := by
    rw [H.card_neighborhood_eq_codegree (by omega) hYcard]
    exact H.minCodegree_le_codegree hYcard
  have hnot_disj : ¬ Disjoint (H.neighborhood Y) A := by
    intro hdisj
    have hcard : #(H.neighborhood Y) + #A ≤ n := by
      rw [← card_union_of_disjoint hdisj]
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  obtain ⟨y, hy⟩ := not_disjoint_iff.mp hnot_disj
  have hy_mem := (H.mem_neighborhood_iff_insert (by omega) hYcard).mp hy.1
  have he_sub : insert y Y ⊆ A := insert_subset hy.2 hYA
  let e_sub : Finset ↥A := (insert y Y).subtype (· ∈ A)
  have he_map : e_sub.map (Function.Embedding.subtype _) = insert y Y := by
    ext x
    simp only [e_sub, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨_, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, he_sub hx⟩, hx, rfl⟩⟩
  have he_restrict : e_sub ∈ (H.restrict A).edges :=
    mem_edges_restrict_iff.mpr (he_map.symm ▸ hy_mem.2)
  have he_card : Fintype.card ↥e_sub = k := by
    rw [Fintype.card_coe, (H.restrict A).edge_card e_sub he_restrict]
  let φ : Fin k ≃ ↥e_sub := (Fintype.equivFinOfCardEq he_card).symm
  refine embeds_iff.mpr ⟨fun i ↦ (φ i).1, isEmbed_iff.mpr
    ⟨Subtype.val_injective.comp φ.injective, isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩
  have he₀_univ : e₀ = univ :=
    eq_univ_of_card e₀ (by rw [mem_edges_complete.mp he₀, Fintype.card_fin])
  have himg : e₀.image (fun i ↦ (φ i).1) = e_sub := by
    rw [he₀_univ]
    ext v
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2, fun hv ↦ ⟨φ.symm ⟨v, hv⟩, by simp⟩⟩
  rwa [himg]

/-- For `2 ≤ k`, `F_2^k` (`iteratedColorHypergraph k _ 2`) is not `2`-colorable and has codegree
Turán density `1 / 2`. -/
theorem gamma_F2 {k : ℕ} (hk : 2 ≤ k) :
    ¬ (iteratedColorHypergraph k (by omega) 2).IsColorable 2 ∧
      singleMinCodegreeTuranDensity (iteratedColorHypergraph k (by omega) 2) = 1 / 2 := by
  have hnot : ¬ (iteratedColorHypergraph k (by omega) 2).IsColorable 2 :=
    not_isColorable_iteratedColorHypergraph hk (by omega)
  refine ⟨hnot, le_antisymm ?_ ?_⟩
  · let F₂ := iteratedColorFinHypergraph k (by omega) 2
    rw [singleMinCodegreeTuranDensity_congr (isIso_iteratedColorHypergraph_fin k (by omega) 2),
      ← minCodegreeTuranDensity_singleton_eq F₂]
    refine minCodegreeTuranDensity_le_of_threshold (by norm_num) fun ε hε ↦ ?_
    let s : ℕ := 2 * (k - 2) + 1
    let XType := {X : Finset (Fin s) // #X = k - 1}
    let m : ℕ := Fintype.card XType
    let N : ℕ := max s (Nat.ceil ((s + m * k + k : ℝ) / ε) + 1)
    refine (eventually_ge_atTop N).mono fun n hn H hHfree ↦ ?_
    by_contra hlt
    have hdeg : (1 / 2 + ε) * (n : ℝ) ≤ (H.minCodegree : ℝ) := not_lt.mp hlt
    have hsn : s ≤ n := le_trans (le_max_left _ _) hn
    have hN2 : Nat.ceil ((s + m * k + k : ℝ) / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : 0 < n := lt_of_lt_of_le (by positivity : 0 < s) hsn
    have heps_n : (s + m * k + k : ℝ) < ε * (n : ℝ) := by
      have hceil : (s + m * k + k : ℝ) / ε < (n : ℝ) :=
        (Nat.le_ceil _).trans_lt
          (by exact_mod_cast (by omega : Nat.ceil ((s + m * k + k : ℝ) / ε) < n))
      linarith [(div_lt_iff₀ hε).mp hceil]
    have hmin_ge : s + m * k + k ≤ H.minCodegree := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hmin_gt : ((s + m * k + k : ℕ) : ℝ) < (H.minCodegree : ℝ) := by
        push_cast
        nlinarith
      exact Nat.le_of_lt (by exact_mod_cast hmin_gt)
    have htwo_min : n + (s + m * k) < 2 * H.minCodegree := by
      have hlt_real : (n : ℝ) + ((s + m * k : ℕ) : ℝ) < 2 * (H.minCodegree : ℝ) := by
        push_cast at heps_n ⊢
        nlinarith
      exact_mod_cast hlt_real
    obtain ⟨S₀, _, hS₀card⟩ := exists_subset_card_eq (show s ≤ #(univ : Finset (Fin n)) by simpa)
    let φS : Fin s ≃ ↥S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀card])).symm
    let fS : Fin s ↪ Fin n := ⟨fun i ↦ (φS i).1, Subtype.val_injective.comp φS.injective⟩
    have hfS_range : (univ : Finset (Fin s)).map fS = S₀ := by
      ext v
      simp only [Finset.mem_map, fS]
      exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (φS i).2, fun hv ↦ ⟨φS.symm ⟨v, hv⟩, mem_univ _, by simp⟩⟩
    let eX : XType ≃ Fin m := Fintype.equivFin XType
    let Xfn : ℕ → Finset (Fin n) := fun i ↦
      if hi : i < m then (eX.symm ⟨i, hi⟩).1.map fS else ∅
    have hstep : ∀ i < m, ∀ used : Finset (Fin n), #used ≤ #S₀ + i * Fintype.card (Fin k) →
        (complete k (Fin k)).Embeds (H.restrict (H.neighborhood (Xfn i) \ used)) := by
      intro i hi used hused
      have hXi_card : #(Xfn i) = k - 1 := by
        simp [Xfn, hi, (eX.symm ⟨i, hi⟩).2]
      have hnbd_card : H.minCodegree ≤ #(H.neighborhood (Xfn i)) := by
        rw [H.card_neighborhood_eq_codegree (by omega) hXi_card]
        exact H.minCodegree_le_codegree hXi_card
      have hused_le : #used ≤ s + m * k := by
        rw [hS₀card, Fintype.card_fin] at hused
        have hik : i * k ≤ m * k := Nat.mul_le_mul_right k hi.le
        omega
      have hA_ge : H.minCodegree - (s + m * k) ≤ #(H.neighborhood (Xfn i) \ used) := by
        have h1 := card_sdiff_add_card_inter (H.neighborhood (Xfn i)) used
        have h2 : #(H.neighborhood (Xfn i) ∩ used) ≤ #used :=
          card_le_card inter_subset_right
        omega
      have hA1 : k - 1 ≤ #(H.neighborhood (Xfn i) \ used) := by omega
      have hA2 : n < H.minCodegree + #(H.neighborhood (Xfn i) \ used) := by omega
      exact embeds_complete_restrict_of_card hk H _ hA1 hA2
    obtain ⟨g, hg_emb, hg_mem, hg_disj⟩ :=
      greedy_embeds_neighborhood hn_pos H (complete k (Fin k)) S₀ Xfn hstep m le_rfl
    have hemb₂ : (iteratedColorHypergraph k (by omega) 2).Embeds H := by
      refine embeds_iteratedColorHypergraph_step (by omega) 0 n H fS
        (fun X ↦ g (eX X).1)
        (fun X ↦ by rw [iteratedColorHypergraph_one]; exact hg_emb _ (eX X).2)
        (fun X v ↦ ?_) (fun X v ↦ ?_)
        (fun X₁ X₂ hne v₁ v₂ ↦ hg_disj _ (eX X₁).2 _ (eX X₂).2
          (fun h ↦ hne (eX.injective (Fin.ext h))) v₁ v₂)
      · have hXfn : Xfn (eX X).1 = X.1.map fS := by
          simp [Xfn, (eX X).2]
        exact hXfn ▸ (Finset.mem_sdiff.mp (hg_mem _ (eX X).2 v)).1
      · rw [hfS_range]
        exact (Finset.mem_sdiff.mp (hg_mem _ (eX X).2 v)).2
    have hembF₂ : F₂.Embeds H :=
      isIso_comp_embeds (isIso_iteratedColorHypergraph_fin k (by omega) 2).symm hemb₂
    exact (isFree_singleton_iff.mp hHfree) hembF₂
  · have hkz := keevashZhao_prop hk (by omega : 1 ≤ 2) hnot
    norm_num at hkz
    exact hkz

end GreedyAndF2

/-! ### 4. Codegree Turán Density of `F_r^k` for All `r ≥ 1` -/

section SequenceDensity

private lemma embeds_complete_of_edges_nonempty {k n : ℕ}
    (H : TauCeti.UniformHypergraph k (Fin n)) (hne : H.edges.Nonempty) :
    (complete k (Fin k)).Embeds H := by
  rcases hne with ⟨e, he⟩
  have he_card : Fintype.card ↥e = k := by rw [Fintype.card_coe, H.edge_card e he]
  let φ : Fin k ≃ ↥e := (Fintype.equivFinOfCardEq he_card).symm
  refine embeds_iff.mpr ⟨fun i ↦ (φ i).1, isEmbed_iff.mpr
    ⟨Subtype.val_injective.comp φ.injective, isHom_iff.mpr fun e₀ he₀ ↦ ?_⟩⟩
  have he₀_univ : e₀ = univ :=
    eq_univ_of_card e₀ (by rw [mem_edges_complete.mp he₀, Fintype.card_fin])
  have himg : e₀.image (fun i ↦ (φ i).1) = e := by
    rw [he₀_univ]
    ext v
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ i).2, fun hv ↦ ⟨φ.symm ⟨v, hv⟩, by simp⟩⟩
  rwa [himg]

private lemma card_neighborhood_restrict {k n : ℕ} (hk : 1 ≤ k)
    (H : TauCeti.UniformHypergraph k (Fin n)) (A : Finset (Fin n))
    (T_sub : Finset ↥A) (hT : #T_sub = k - 1) :
    (H.restrict A).codegree T_sub =
      #(H.neighborhood (T_sub.map (Function.Embedding.subtype _)) ∩ A) := by
  let T : Finset (Fin n) := T_sub.map (Function.Embedding.subtype _)
  have hT_card : #T = k - 1 := by rw [card_map, hT]
  rw [← (H.restrict A).card_neighborhood_eq_codegree hk hT]
  refine card_bij (fun v _ ↦ v.1) (fun v hv ↦ ?_) (fun _ _ _ _ hEq ↦ Subtype.ext hEq)
    (fun x hx ↦ ?_)
  · have hv_mem := ((H.restrict A).mem_neighborhood_iff_insert hk hT).mp hv
    have hvT : v.1 ∉ T := fun h ↦ by
      rcases Finset.mem_map.mp h with ⟨w, hw, hwv⟩
      exact hv_mem.1 (Subtype.ext hwv ▸ hw)
    have hins : insert v.1 T ∈ H.edges := by
      have himg : (insert v T_sub).map (Function.Embedding.subtype _) = insert v.1 T := by
        simp [T]
      exact himg ▸ mem_edges_restrict_iff.mp hv_mem.2
    exact mem_inter.mpr ⟨(H.mem_neighborhood_iff_insert hk hT_card).mpr ⟨hvT, hins⟩, v.2⟩
  · rcases mem_inter.mp hx with ⟨hxN, hxA⟩
    have hx_mem := (H.mem_neighborhood_iff_insert hk hT_card).mp hxN
    refine ⟨⟨x, hxA⟩, ((H.restrict A).mem_neighborhood_iff_insert hk hT).mpr ⟨?_, ?_⟩, rfl⟩
    · intro h
      exact hx_mem.1 (Finset.mem_map.mpr ⟨⟨x, hxA⟩, h, rfl⟩)
    · rw [mem_edges_restrict_iff]
      have himg : (insert ⟨x, hxA⟩ T_sub).map (Function.Embedding.subtype _) = insert x T := by
        simp [T]
      exact himg ▸ hx_mem.2

private lemma singleMinCodegreeTuranDensity_iteratedColorHypergraph_succ {k : ℕ} (hk : 2 ≤ k) :
    ∀ r : ℕ, singleMinCodegreeTuranDensity (iteratedColorHypergraph k (by omega) (r + 1)) =
      (r : ℝ) / ((r + 1 : ℕ) : ℝ)
  | 0 => by
      have h0 : ((0 : ℕ) : ℝ) / ((0 + 1 : ℕ) : ℝ) = 0 := by norm_num
      rw [h0]
      refine le_antisymm ?_ (singleMinCodegreeTuranDensity_nonneg _)
      let F₁ := iteratedColorFinHypergraph k (by omega) 1
      rw [singleMinCodegreeTuranDensity_congr (isIso_iteratedColorHypergraph_fin k (by omega) 1),
        ← minCodegreeTuranDensity_singleton_eq F₁]
      refine minCodegreeTuranDensity_le_of_threshold le_rfl fun ε hε ↦ ?_
      let N : ℕ := max (k - 1) (Nat.ceil (1 / ε) + 1)
      refine (eventually_ge_atTop N).mono fun n hn H hHfree ↦ ?_
      by_contra hlt
      have hdeg : ε * (n : ℝ) ≤ (H.minCodegree : ℝ) := by
        simpa using not_lt.mp hlt
      have hkn : k - 1 ≤ n := le_trans (le_max_left _ _) hn
      have h1n : (1 : ℝ) ≤ ε * (n : ℝ) := by
        have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
        have hN2 : Nat.ceil (1 / ε) + 1 ≤ n := le_trans (le_max_right _ _) hn
        have hle : 1 / ε ≤ (n : ℝ) :=
          hceil.trans (by exact_mod_cast (by omega : Nat.ceil (1 / ε) ≤ n))
        linarith [(div_le_iff₀ hε).mp hle]
      have hmin_pos : 1 ≤ H.minCodegree := by
        have h1_le : (1 : ℝ) ≤ (H.minCodegree : ℝ) := h1n.trans hdeg
        exact_mod_cast h1_le
      obtain ⟨S, _, hS_eq⟩ := exists_codegree_eq_minCodegree H (by simpa using hkn)
      have hS_pos : 1 ≤ H.codegree S := hS_eq.symm ▸ hmin_pos
      have hne : H.edges.Nonempty := by
        rw [codegree_def] at hS_pos
        rcases Finset.card_pos.mp hS_pos with ⟨e, he⟩
        exact ⟨e, (mem_filter.mp he).1⟩
      have hemb₁ : (iteratedColorHypergraph k (by omega) 1).Embeds H := by
        rw [iteratedColorHypergraph_one]
        exact embeds_complete_of_edges_nonempty H hne
      have hembF₁ : F₁.Embeds H :=
        isIso_comp_embeds (isIso_iteratedColorHypergraph_fin k (by omega) 1).symm hemb₁
      exact (isFree_singleton_iff.mp hHfree) hembF₁
  | r + 1 => by
      have ih := singleMinCodegreeTuranDensity_iteratedColorHypergraph_succ hk r
      have hnot : ¬ (iteratedColorHypergraph k (by omega) (r + 2)).IsColorable (r + 2) :=
        not_isColorable_iteratedColorHypergraph hk (by omega)
      refine le_antisymm ?_ ?_
      · let F_next := iteratedColorFinHypergraph k (by omega) (r + 2)
        rw [singleMinCodegreeTuranDensity_congr
          (isIso_iteratedColorHypergraph_fin k (by omega) (r + 2)),
          ← minCodegreeTuranDensity_singleton_eq F_next]
        refine minCodegreeTuranDensity_le_of_threshold (by positivity) fun ε hε ↦ ?_
        let F_prev := iteratedColorHypergraph k (by omega) (r + 1)
        obtain ⟨n₀, hn₀⟩ := eventually_embeds_of_minCodegree_ge F_prev hε
        let s : ℕ := (r + 2) * (k - 2) + 1
        let XType := {X : Finset (Fin s) // #X = k - 1}
        let m : ℕ := Fintype.card XType
        let v_prev : ℕ := Fintype.card (IteratedColorVertex k (r + 1))
        let C : ℕ := s + m * v_prev
        let N : ℕ := max s (max (Nat.ceil ((C : ℝ) / ε) + 1) (2 * (n₀ + (k - 1))))
        refine (eventually_ge_atTop N).mono fun n hn H hHfree ↦ ?_
        by_contra hlt
        have hdeg : (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) + ε) * (n : ℝ) ≤
            (H.minCodegree : ℝ) := not_lt.mp hlt
        have hsn : s ≤ n := le_trans (le_max_left _ _) hn
        have hn_pos : 0 < n := lt_of_lt_of_le (by positivity : 0 < s) hsn
        have hC_le : (C : ℝ) ≤ ε * (n : ℝ) := by
          have hN2 : Nat.ceil ((C : ℝ) / ε) + 1 ≤ n :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
          have hceil : (C : ℝ) / ε ≤ (n : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((C : ℝ) / ε) ≤ n))
          linarith [(div_le_iff₀ hε).mp hceil]
        have hn0_le : 2 * (n₀ + (k - 1)) ≤ n :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
        obtain ⟨S₀, _, hS₀card⟩ :=
          exists_subset_card_eq (show s ≤ #(univ : Finset (Fin n)) by simpa)
        let φS : Fin s ≃ ↥S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀card])).symm
        let fS : Fin s ↪ Fin n := ⟨fun i ↦ (φS i).1, Subtype.val_injective.comp φS.injective⟩
        have hfS_range : (univ : Finset (Fin s)).map fS = S₀ := by
          ext v
          simp only [Finset.mem_map, fS]
          exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ (φS i).2,
            fun hv ↦ ⟨φS.symm ⟨v, hv⟩, mem_univ _, by simp⟩⟩
        let eX : XType ≃ Fin m := Fintype.equivFin XType
        let Xfn : ℕ → Finset (Fin n) := fun i ↦
          if hi : i < m then (eX.symm ⟨i, hi⟩).1.map fS else ∅
        have hstep : ∀ i < m, ∀ used : Finset (Fin n), #used ≤ #S₀ + i * v_prev →
            F_prev.Embeds (H.restrict (H.neighborhood (Xfn i) \ used)) := by
          intro i hi used hused
          let A : Finset (Fin n) := H.neighborhood (Xfn i) \ used
          have hXi_card : #(Xfn i) = k - 1 := by
            simp [Xfn, hi, (eX.symm ⟨i, hi⟩).2]
          have hnbd_card : H.minCodegree ≤ #(H.neighborhood (Xfn i)) := by
            rw [H.card_neighborhood_eq_codegree (by omega) hXi_card]
            exact H.minCodegree_le_codegree hXi_card
          have hused_le : #used ≤ C := by
            have hiv : i * v_prev ≤ m * v_prev := Nat.mul_le_mul_right v_prev hi.le
            simpa [C, hS₀card] using hused.trans (Nat.add_le_add_left hiv #S₀)
          have hA_nat : H.minCodegree - C ≤ #A := by
            dsimp only [A]
            have h1 := card_sdiff_add_card_inter (H.neighborhood (Xfn i)) used
            have h2 : #(H.neighborhood (Xfn i) ∩ used) ≤ #used :=
              card_le_card inter_subset_right
            omega
          have hA_sub : (H.minCodegree : ℝ) - (C : ℝ) ≤ (#A : ℝ) := by
            rcases le_or_gt C H.minCodegree with hle | hlt
            · rw [← Nat.cast_sub hle]
              exact_mod_cast hA_nat
            · have hlt' : (H.minCodegree : ℝ) < (C : ℝ) := by exact_mod_cast hlt
              have h0 : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
              linarith
          have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
          have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
          have hA_ratio : ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) * (n : ℝ) ≤ (#A : ℝ) := by
            linarith
          have hhalf_le : ((n₀ + (k - 1) : ℕ) : ℝ) ≤
              ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) * (n : ℝ) := by
            have h1 : ((n₀ + (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
              have h2n : (2 : ℝ) * ((n₀ + (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0_le
              linarith
            have h2 : (1 : ℝ) / 2 ≤ ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ (by norm_num) hr2_pos]
              push_cast
              linarith
            have h3 : (n : ℝ) / 2 = (1 / 2) * (n : ℝ) := by ring
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            exact h1.trans (h3 ▸ mul_le_mul_of_nonneg_right h2 hn_nn)
          have hA_n0_k : n₀ + (k - 1) ≤ #A := by
            exact_mod_cast (hhalf_le.trans hA_ratio)
          have hA_n0 : n₀ ≤ #A := le_trans (Nat.le_add_right _ _) hA_n0_k
          have hA_k : k - 1 ≤ #A := le_trans (Nat.le_add_left _ _) hA_n0_k
          obtain ⟨T_sub, hT_card, hT_eq⟩ :=
            exists_codegree_eq_minCodegree (H.restrict A) (by simpa using hA_k)
          let T := T_sub.map (Function.Embedding.subtype _)
          have hT_map_card : #T = k - 1 := by rw [card_map, hT_card]
          have hmin_eq : (H.restrict A).minCodegree = #(H.neighborhood T ∩ A) := by
            rw [← hT_eq]
            exact card_neighborhood_restrict (by omega) H A T_sub hT_card
          have hunion : #(H.neighborhood T ∪ A) ≤ n :=
            (card_le_univ _).trans_eq (Fintype.card_fin n)
          have hinter : #(H.neighborhood T) + #A ≤ n + #(H.neighborhood T ∩ A) := by
            rw [← card_union_add_card_inter]
            exact Nat.add_le_add_right hunion _
          have hT_nbd : H.minCodegree ≤ #(H.neighborhood T) := by
            rw [H.card_neighborhood_eq_codegree (by omega) hT_map_card]
            exact H.minCodegree_le_codegree hT_map_card
          have hmin_real : (H.minCodegree : ℝ) + (#A : ℝ) - (n : ℝ) ≤
              ((H.restrict A).minCodegree : ℝ) := by
            rw [hmin_eq]
            have h_nat : H.minCodegree + #A ≤ n + #(H.neighborhood T ∩ A) :=
              (Nat.add_le_add_right hT_nbd #A).trans hinter
            have h_real : (H.minCodegree : ℝ) + (#A : ℝ) ≤
                (n : ℝ) + (#(H.neighborhood T ∩ A) : ℝ) := by exact_mod_cast h_nat
            linarith
          have hA_le_n : (#A : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by simpa using card_le_univ A : #A ≤ n)
          have hdiv_ratio : (n : ℝ) / ((r + 2 : ℕ) : ℝ) ≤ (#A : ℝ) / ((r + 1 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ hr2_pos hr1_pos]
            have h_mul := mul_le_mul_of_nonneg_right hA_ratio hr2_pos.le
            have h_eq : ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) * (n : ℝ) * ((r + 2 : ℕ) : ℝ) =
                (n : ℝ) * ((r + 1 : ℕ) : ℝ) := by
              field_simp
            linarith
          have hdeg_A : ((r : ℝ) / ((r + 1 : ℕ) : ℝ) + ε) * (#A : ℝ) ≤
              ((H.restrict A).minCodegree : ℝ) := by
            have heps_le : ε * (#A : ℝ) ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hA_le_n hε.le
            have h_lhs : ((r : ℝ) / ((r + 1 : ℕ) : ℝ) + ε) * (#A : ℝ) =
                (#A : ℝ) - (#A : ℝ) / ((r + 1 : ℕ) : ℝ) + ε * (#A : ℝ) := by
              push_cast
              field_simp
              ring
            have h_rhs : (((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) + ε) * (n : ℝ) + (#A : ℝ) -
                (n : ℝ) = (#A : ℝ) - (n : ℝ) / ((r + 2 : ℕ) : ℝ) + ε * (n : ℝ) := by
              push_cast
              field_simp
              ring
            linarith
          refine hn₀ (H.restrict A) (by simpa using hA_n0) ?_
          simpa [F_prev, ih] using hdeg_A
        obtain ⟨g, hg_emb, hg_mem, hg_disj⟩ :=
          greedy_embeds_neighborhood hn_pos H F_prev S₀ Xfn hstep m le_rfl
        have hemb_next : (iteratedColorHypergraph k (by omega) (r + 2)).Embeds H := by
          refine embeds_iteratedColorHypergraph_step (by omega) r n H fS
            (fun X ↦ g (eX X).1) (fun X ↦ hg_emb _ (eX X).2) (fun X v ↦ ?_) (fun X v ↦ ?_)
            (fun X₁ X₂ hne v₁ v₂ ↦ hg_disj _ (eX X₁).2 _ (eX X₂).2
              (fun h ↦ hne (eX.injective (Fin.ext h))) v₁ v₂)
          · have hXfn : Xfn (eX X).1 = X.1.map fS := by simp [Xfn, (eX X).2]
            exact hXfn ▸ (Finset.mem_sdiff.mp (hg_mem _ (eX X).2 v)).1
          · rw [hfS_range]
            exact (Finset.mem_sdiff.mp (hg_mem _ (eX X).2 v)).2
        have hembF_next : F_next.Embeds H :=
          isIso_comp_embeds (isIso_iteratedColorHypergraph_fin k (by omega) (r + 2)).symm hemb_next
        exact (isFree_singleton_iff.mp hHfree) hembF_next
      · have hkz := keevashZhao_prop hk (by omega : 1 ≤ r + 2) hnot
        have heq : (((r + 2 : ℕ) : ℝ) - 1) / ((r + 2 : ℕ) : ℝ) =
            ((r + 1 : ℕ) : ℝ) / ((r + 2 : ℕ) : ℝ) := by
          push_cast
          ring
        exact heq ▸ hkz

/-- For all `k ≥ 3` and `r ≥ 1`, `F_r^k` (`iteratedColorHypergraph k _ r`) is not `r`-colorable
and has codegree Turán density `(r - 1) / r`. -/
theorem iteratedColorHypergraph_spec {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) :
    ¬ (iteratedColorHypergraph k (by omega) r).IsColorable r ∧
      singleMinCodegreeTuranDensity (iteratedColorHypergraph k (by omega) r) =
        ((r : ℝ) - 1) / (r : ℝ) := by
  rcases r with _ | r
  · omega
  refine ⟨not_isColorable_iteratedColorHypergraph (by omega) (by omega), ?_⟩
  rw [singleMinCodegreeTuranDensity_iteratedColorHypergraph_succ (by omega) r]
  push_cast
  ring

end SequenceDensity

end Papers.arxiv_2601_00758
