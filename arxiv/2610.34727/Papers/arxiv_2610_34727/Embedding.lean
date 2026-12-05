module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Byakuno, "An isometric embedding of
   the space of non-increasing sequences with non-negative terms into the Gromov-Hausdorff
   space", arXiv:2610.34727, https://arxiv.org/abs/2610.34727. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34727.FiniteEmbedding

/-!
# Rank Stabilization, Limit Construction, and Isometric Embedding for `arXiv:2610.34727`

Formalizes Section 4 and Theorem 1.1:
1. Rank stabilization: extending $(a_k)_{k \in [n_0]} \in
   \overline{\mathbb{R}^{n_0}_+}$ by $0$ to $\overline{\mathbb{R}^{n_1}_+}$ ($n_0 \le n_1$)
   preserves the point $P_{n_0}(a) = P_{n_1}(a) \in \mathcal{M}$.
2. Truncation distance identity: for every $a \in \overline{\ell^\infty_+}$ and $n_0 < n_1$,
   $2\,d_{\mathrm{GH}}(P_{n_0}(a|_{[n_0]}), P_{n_1}(a|_{[n_1]})) = a_{n_0}$.
3. Sharp Cauchy criterion & counterexample: $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is Cauchy in
   $\mathcal{M}$ if and only if $\lim_{n \to \infty} a_n = 0$ (failing for $a = (1, 1, 1, \dots)$).
4. Isometric embedding on $c_0 \cap \overline{\ell^\infty_+}$: the limit $P(a) = \lim_{n \to \infty}
   P_n(a|_{[n]}) \in \mathcal{M}$ satisfies $2\,d_{\mathrm{GH}}(P(a), P(b)) = \sup_{n \in
   \mathbb{N}} |a_n - b_n|$, so $\mathfrak{P}(a) = P(2a)$ is an isometric embedding of
   $c_0 \cap \overline{\ell^\infty_+}$ into $\mathcal{M}$.

## Main declarations

- `Papers.arxiv_2610_34727.separationQuotientExtendZeroFinIsometryEquiv`: explicit isometry
  between the metric quotients of $(\mathfrak{P}_{n_0}, d_a)$ and $(\mathfrak{P}_{n_1},
  d_{\mathrm{ext}(a)})$ for $n_0 \le n_1$.
- `Papers.arxiv_2610_34727.powGHFinClosure_extendZeroFin_eq`: rank stabilization
  (`lemma:rank`) $P_{n_1}(a) = P_{n_0}(a)$ in `GromovHausdorff.GHSpace`.
- `Papers.arxiv_2610_34727.two_mul_dist_powGHFinClosure_truncate`: exact truncation step
  distance $2\,d_{\mathrm{GH}}(P_{n_0}(a), P_{n_1}(a)) = a_{n_0}$ for $n_0 < n_1$.
- `Papers.arxiv_2610_34727.not_cauchySeq_powGHFinClosure_constOne`: counterexample showing
  $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is not Cauchy for $a = (1, 1, 1, \dots)$.
- `Papers.arxiv_2610_34727.cauchySeq_powGHFinClosure_truncate_iff`: characterization of Cauchy
  convergence of $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ by $\lim_{n \to \infty} a_n = 0$.
- `Papers.arxiv_2610_34727.VanishingNonincreasingNonnegSeq`,
  `Papers.arxiv_2610_34727.limitGH`, `Papers.arxiv_2610_34727.embedGH`,
  `Papers.arxiv_2610_34727.isometry_embedGH`: repaired limit map $P$ and isometric embedding
  $\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+} \to \mathcal{M}$.

## Source correspondence

- `ell2GHsp_20261026.tex`, Section 1 (lines 77–91 `\label{mthm}`),
  Section 4 (lines 390–429 `\label{lemma:rank}`, lines 431–455 limit and embedding).

## Formalization Notes

- In `ell2GHsp_20261026.tex`, lines 441–442 infer from convergence of $(a_n)_{n \in \mathbb{N}}
  \in \overline{\ell^\infty_+}$ that $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is Cauchy in
  $\mathcal{M}$; since $2\,d_{\mathrm{GH}}(P_{n_0}, P_{n_1}) = a_{n_0}$ for $n_0 < n_1$, this
  holds if and only if $\lim_{n \to \infty} a_n = 0$ (disproved for $a = (1, 1, \dots)$ in
  `not_cauchySeq_powGHFinClosure_constOne`, and repaired on $c_0 \cap \overline{\ell^\infty_+}$ in
  `isometry_embedGH`).
-/

public section

open scoped symmDiff Topology

namespace Papers.arxiv_2610_34727

/-! ### Lemma `lemma:rank`: rank stabilization under zero-extension -/

private def castEmb {n₀ n₁ : ℕ} (h : n₀ ≤ n₁) : Fin n₀ ↪ Fin n₁ :=
  ⟨Fin.castLE h, Fin.castLE_injective h⟩

private lemma map_symmDiff_castEmb {n₀ n₁ : ℕ} (h : n₀ ≤ n₁) (s t : Finset (Fin n₀)) :
    (s ∆ t).map (castEmb h) = s.map (castEmb h) ∆ t.map (castEmb h) := by
  ext k
  simp only [Finset.mem_map, Finset.mem_symmDiff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨⟨x, hx.1, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hx.2 ((castEmb h).injective hyx ▸ hy)⟩
    · exact Or.inr ⟨⟨x, hx.1, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hx.2 ((castEmb h).injective hyx ▸ hy)⟩
  · rintro (⟨⟨x, hx, rfl⟩, hnot⟩ | ⟨⟨x, hx, rfl⟩, hnot⟩)
    · exact ⟨x, Or.inl ⟨hx, fun hxt ↦ hnot ⟨x, hxt, rfl⟩⟩, rfl⟩
    · exact ⟨x, Or.inr ⟨hx, fun hxs ↦ hnot ⟨x, hxs, rfl⟩⟩, rfl⟩

private lemma finPairing_extendZeroFin_map {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonnegDecreasingFin n₀) (s : Finset (Fin n₀)) :
    finPairing (extendZeroFin n₁ a).1 (s.map (castEmb h)) = finPairing a.1 s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hs' : (s.map (castEmb h)).Nonempty := hs.map
    rw [finPairing_nonempty _ hs', finPairing_nonempty _ hs, extendZeroFin_apply]
    have hmin : ((s.map (castEmb h)).min' hs' : ℕ) = (s.min' hs : ℕ) := by
      apply le_antisymm
      · have hmem : castEmb h (s.min' hs) ∈ s.map (castEmb h) :=
          Finset.mem_map_of_mem _ (Finset.min'_mem s hs)
        exact Fin.le_def.mp (Finset.min'_le _ _ hmem)
      · obtain ⟨k, hk, hkeq⟩ := Finset.mem_map.mp (Finset.min'_mem (s.map (castEmb h)) hs')
        have hle : (s.min' hs : ℕ) ≤ (k : ℕ) := Fin.le_def.mp (Finset.min'_le s k hk)
        have hval : (k : ℕ) = ((s.map (castEmb h)).min' hs' : ℕ) := congrArg Fin.val hkeq
        omega
    have hklt : ((s.map (castEmb h)).min' hs' : ℕ) < n₀ := by
      rw [hmin]
      exact (s.min' hs).2
    rw [dite_eq_left hklt]
    exact congrArg a.1 (Fin.ext hmin)

private lemma finPairing_extendZeroFin_symmDiff_map_preimage {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonnegDecreasingFin n₀) (y : Finset (Fin n₁)) :
    finPairing (extendZeroFin n₁ a).1
      (((y.preimage (castEmb h) (castEmb h).injective.injOn).map (castEmb h)) ∆ y) = 0 := by
  set z : Finset (Fin n₁) := (y.preimage (castEmb h) (castEmb h).injective.injOn).map (castEmb h)
  rcases (z ∆ y).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · rw [finPairing_nonempty _ hne, extendZeroFin_apply]
    have hnotlt : ¬ (((z ∆ y).min' hne : ℕ) < n₀) := by
      intro hlt
      let k₀ : Fin n₀ := ⟨((z ∆ y).min' hne : ℕ), hlt⟩
      have hcast : castEmb h k₀ = (z ∆ y).min' hne := Fin.ext rfl
      have hmem_sd : castEmb h k₀ ∈ z ∆ y := by
        rw [hcast]
        exact Finset.min'_mem (z ∆ y) hne
      have hmem_iff : castEmb h k₀ ∈ z ↔ castEmb h k₀ ∈ y := by
        simp [z, castEmb]
      rw [Finset.mem_symmDiff] at hmem_sd
      tauto
    exact dite_eq_right hnotlt

/-- Explicit isometric equivalence between `SeparationQuotient (PowPseudoSpace a)` and
`SeparationQuotient (PowPseudoSpace (extendZeroFin n₁ a))` for $n_0 \le n_1$. -/
noncomputable def separationQuotientExtendZeroFinIsometryEquiv {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonnegDecreasingFin n₀) :
    SeparationQuotient (PowPseudoSpace a) ≃ᵢ
      SeparationQuotient (PowPseudoSpace (extendZeroFin n₁ a)) where
  toFun := SeparationQuotient.lift
    (fun x : PowPseudoSpace a ↦ SeparationQuotient.mk ⟨x.val.map (castEmb h)⟩)
    (fun x₁ x₂ hsep ↦ by
      apply SeparationQuotient.mk_eq_mk.mpr
      rw [Metric.inseparable_iff] at hsep ⊢
      change finPairing (extendZeroFin n₁ a).1
        ((x₁.val.map (castEmb h)) ∆ (x₂.val.map (castEmb h))) = 0
      rw [← map_symmDiff_castEmb, finPairing_extendZeroFin_map]
      exact hsep)
  invFun := SeparationQuotient.lift
    (fun y : PowPseudoSpace (extendZeroFin n₁ a) ↦
      SeparationQuotient.mk ⟨y.val.preimage (castEmb h) (castEmb h).injective.injOn⟩)
    (fun y₁ y₂ hsep ↦ by
      apply SeparationQuotient.mk_eq_mk.mpr
      rw [Metric.inseparable_iff] at hsep ⊢
      have hmap : finPairing (extendZeroFin n₁ a).1
          (((y₁.val.preimage (castEmb h) (castEmb h).injective.injOn) ∆
            (y₂.val.preimage (castEmb h) (castEmb h).injective.injOn)).map (castEmb h)) =
          finPairing a.1
            ((y₁.val.preimage (castEmb h) (castEmb h).injective.injOn) ∆
              (y₂.val.preimage (castEmb h) (castEmb h).injective.injOn)) :=
        finPairing_extendZeroFin_map h a _
      rw [PowPseudoSpace.dist_eq, ← hmap, map_symmDiff_castEmb]
      set z₁ : Finset (Fin n₁) :=
        (y₁.val.preimage (castEmb h) (castEmb h).injective.injOn).map (castEmb h)
      set z₂ : Finset (Fin n₁) :=
        (y₂.val.preimage (castEmb h) (castEmb h).injective.injOn).map (castEmb h)
      have h01 : finPairing (extendZeroFin n₁ a).1 (z₁ ∆ y₁.val) = 0 :=
        finPairing_extendZeroFin_symmDiff_map_preimage h a y₁.val
      have h02 : finPairing (extendZeroFin n₁ a).1 (y₂.val ∆ z₂) = 0 := by
        rw [symmDiff_comm]
        exact finPairing_extendZeroFin_symmDiff_map_preimage h a y₂.val
      have ha1 := (extendZeroFin n₁ a).antitone
      have ha2 := (extendZeroFin n₁ a).nonneg
      have ht1 := finPairing_symmDiff_triangle ha1 ha2 z₁ y₁.val z₂
      have ht2 := finPairing_symmDiff_triangle ha1 ha2 y₁.val y₂.val z₂
      have hdist12 : finPairing (extendZeroFin n₁ a).1 (y₁.val ∆ y₂.val) = 0 := hsep
      have hnonneg : 0 ≤ finPairing (extendZeroFin n₁ a).1 (z₁ ∆ z₂) :=
        finPairing_nonneg ha2 _
      linarith)
  left_inv q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    simp only [SeparationQuotient.lift_mk]
    congr 1
    ext k
    simp [castEmb]
  right_inv q := by
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    simp only [SeparationQuotient.lift_mk]
    apply SeparationQuotient.mk_eq_mk.mpr
    rw [Metric.inseparable_iff]
    exact finPairing_extendZeroFin_symmDiff_map_preimage h a y.val
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    obtain ⟨x₁, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨x₂, rfl⟩ := SeparationQuotient.surjective_mk q₂
    simp only [SeparationQuotient.lift_mk, SeparationQuotient.dist_mk, PowPseudoSpace.dist_eq]
    rw [← map_symmDiff_castEmb, finPairing_extendZeroFin_map]

/-- Rank stabilization on $\overline{\mathbb{R}^{n_0}_+}$: extending
$a \in \overline{\mathbb{R}^{n_0}_+}$ by $0$ to $\overline{\mathbb{R}^{n_1}_+}$ ($n_0 \le n_1$)
leaves $P_{n_1}(a) = P_{n_0}(a)$ unchanged in `GromovHausdorff.GHSpace`. -/
theorem powGHFinClosure_extendZeroFin_eq {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonnegDecreasingFin n₀) :
    powGHFinClosure (extendZeroFin n₁ a) = powGHFinClosure a := by
  let _ : CompactSpace (SeparationQuotient (PowPseudoSpace a)) :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  let _ : CompactSpace (SeparationQuotient (PowPseudoSpace (extendZeroFin n₁ a))) :=
    SeparationQuotient.surjective_mk.compactSpace SeparationQuotient.continuous_mk
  rw [← dist_eq_zero, dist_powGHFinClosure (extendZeroFin n₁ a) a, GromovHausdorff.ghDist,
    GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
      ⟨(separationQuotientExtendZeroFinIsometryEquiv h a).symm⟩,
    dist_self]

/-- Lemma: for $n_0 < n_1$ and $a \in \mathbb{R}^{n_0}_+$, the zero-extended
space $P_{n_1}(a) \in \mathcal{M}$ coincides with $P_{n_0}(a) \in \mathcal{M}$ (i.e., their
representatives are isometric). -/
theorem powGHFinClosure_extendZeroFin_pos_eq {n₀ n₁ : ℕ} (h : n₀ < n₁)
    (a : PosDecreasingFin n₀) :
    powGHFinClosure (extendZeroFin n₁ a.toNonneg) = powGHFin a := by
  rw [powGHFinClosure_extendZeroFin_eq h.le a.toNonneg, powGHFinClosure_toNonneg]

/-! ### Truncation step distance, counterexample, and sharp Cauchy criterion -/

/-- Exact truncation distance (Section 4, line 437): for every $a \in \overline{\ell^\infty_+}$
and $n_0 < n_1$, $2\,d_{\mathrm{GH}}(P_{n_0}(a|_{[n_0]}), P_{n_1}(a|_{[n_1]})) = a_{n_0}$. -/
theorem two_mul_dist_powGHFinClosure_truncate {n₀ n₁ : ℕ} (h : n₀ < n₁)
    (a : NonincreasingNonnegSeq) :
    2 * dist (powGHFinClosure (truncateSeq n₀ a)) (powGHFinClosure (truncateSeq n₁ a)) =
      seqVal a n₀ := by
  rw [← powGHFinClosure_extendZeroFin_eq h.le (truncateSeq n₀ a),
    two_mul_dist_powGHFinClosure]
  let _ : Nonempty (Fin n₁) := ⟨⟨n₀, h⟩⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun k ↦ ?_
    rw [extendZeroFin_apply, truncateSeq_apply]
    split_ifs with hk
    · simp
    · rw [zero_sub, abs_neg, abs_of_nonneg (seqVal_nonneg a k)]
      exact seqVal_antitone a (Nat.not_lt.mp hk)
  · have hstep := le_ciSup
      (f := fun k : Fin n₁ ↦ |(extendZeroFin n₁ (truncateSeq n₀ a)).1 k - (truncateSeq n₁ a).1 k|)
      (Set.toFinite _).bddAbove ⟨n₀, h⟩
    have hat : |(extendZeroFin n₁ (truncateSeq n₀ a)).1 ⟨n₀, h⟩ - (truncateSeq n₁ a).1 ⟨n₀, h⟩| =
        seqVal a n₀ := by
      rw [extendZeroFin_apply, dite_eq_right (Nat.lt_irrefl n₀), truncateSeq_apply, zero_sub,
        abs_neg, abs_of_nonneg (seqVal_nonneg a n₀)]
    rwa [hat] at hstep

/-- Distance upper bound for all $n_0 \le n_1$:
$2\,d_{\mathrm{GH}}(P_{n_0}(a|_{[n_0]}), P_{n_1}(a|_{[n_1]})) \le a_{n_0}$. -/
theorem two_mul_dist_powGHFinClosure_truncate_le {n₀ n₁ : ℕ} (h : n₀ ≤ n₁)
    (a : NonincreasingNonnegSeq) :
    2 * dist (powGHFinClosure (truncateSeq n₀ a)) (powGHFinClosure (truncateSeq n₁ a)) ≤
      seqVal a n₀ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · exact (two_mul_dist_powGHFinClosure_truncate hlt a).le

/-- Counterexample (`ell2GHsp_20261026.tex`, lines 441–442): for the constant sequence
$a = (1, 1, 1, \dots) \in \overline{\ell^\infty_+}$, $(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is not
a Cauchy sequence in `GromovHausdorff.GHSpace`. -/
theorem not_cauchySeq_powGHFinClosure_constOne :
    let a : NonincreasingNonnegSeq :=
      ofAntitoneNonneg (fun _ ↦ 1) (fun _ _ _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    ¬ CauchySeq (fun n : ℕ ↦ powGHFinClosure (truncateSeq n a)) := by
  intro a hcauchy
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
  have hdist := hN N le_rfl (N + 1) (Nat.le_succ N)
  have heq := two_mul_dist_powGHFinClosure_truncate (Nat.lt_succ_self N) a
  have hval : seqVal a N = 1 := seqVal_ofAntitoneNonneg _ _ _ N
  rw [hval] at heq
  linarith

/-- Sharp Cauchy characterization: for $a \in \overline{\ell^\infty_+}$, the sequence
$(P_n(a|_{[n]}))_{n \in \mathbb{N}}$ is Cauchy in `GromovHausdorff.GHSpace` if and only if
$\lim_{n \to \infty} a_n = 0$. -/
theorem cauchySeq_powGHFinClosure_truncate_iff (a : NonincreasingNonnegSeq) :
    CauchySeq (fun n : ℕ ↦ powGHFinClosure (truncateSeq n a)) ↔
      Filter.Tendsto (seqVal a) Filter.atTop (𝓝 0) := by
  constructor
  · intro hcauchy
    rw [Metric.cauchySeq_iff] at hcauchy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn (n + 1) (hn.trans (Nat.le_succ n))
    have heq := two_mul_dist_powGHFinClosure_truncate (Nat.lt_succ_self n) a
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqVal_nonneg a n)]
    linarith
  · intro htendsto
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at htendsto
    obtain ⟨N, hN⟩ := htendsto ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hN' : seqVal a N < ε := by
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (seqVal_nonneg a N)] at h
      exact h
    have hNm := two_mul_dist_powGHFinClosure_truncate_le hm a
    have hNn := two_mul_dist_powGHFinClosure_truncate_le hn a
    have htri : dist (powGHFinClosure (truncateSeq m a)) (powGHFinClosure (truncateSeq n a)) ≤
        dist (powGHFinClosure (truncateSeq N a)) (powGHFinClosure (truncateSeq m a)) +
          dist (powGHFinClosure (truncateSeq N a)) (powGHFinClosure (truncateSeq n a)) := by
      rw [dist_comm (powGHFinClosure (truncateSeq N a)) (powGHFinClosure (truncateSeq m a))]
      exact dist_triangle _ _ _
    linarith

/-! ### Limit map $P$ and isometric embedding $\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+}
\to \mathcal{M}$ -/

/-- The subspace $c_0 \cap \overline{\ell^\infty_+}$ of non-increasing non-negative sequences
converging to $0$. -/
def vanishingNonincreasingNonnegSet : Set NonincreasingNonnegSeq :=
  {a | Filter.Tendsto (seqVal a) Filter.atTop (𝓝 0)}

/-- The metric subspace $c_0 \cap \overline{\ell^\infty_+} \subset \overline{\ell^\infty_+}$. -/
abbrev VanishingNonincreasingNonnegSeq : Type :=
  vanishingNonincreasingNonnegSet

/-- Every zero-extended finite tuple $a \in \overline{\mathbb{R}^n_+}$ belongs to
$c_0 \cap \overline{\ell^\infty_+}$. -/
theorem extendZero_mem_vanishing (n : ℕ) (a : NonnegDecreasingFin n) :
    extendZero n a ∈ vanishingNonincreasingNonnegSet := by
  rw [vanishingNonincreasingNonnegSet, Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  refine ⟨n, fun k hk ↦ ?_⟩
  rw [seqVal_extendZero, dite_eq_right (Nat.not_lt.mpr hk), Real.dist_eq, sub_zero, abs_zero]
  exact hε

/-- Double a sequence in $c_0 \cap \overline{\ell^\infty_+}$. -/
noncomputable def twoMulVanishingSeq (a : VanishingNonincreasingNonnegSeq) :
    VanishingNonincreasingNonnegSeq :=
  ⟨twoMulSeq a.1, by
    have ha : Filter.Tendsto (seqVal a.1) Filter.atTop (𝓝 0) := a.2
    have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * seqVal a.1 n) Filter.atTop (𝓝 (2 * 0)) :=
      ha.const_mul 2
    rw [mul_zero] at h2
    have hfun : seqVal (twoMulSeq a.1) = fun n : ℕ ↦ 2 * seqVal a.1 n :=
      funext (seqVal_twoMulSeq a.1)
    change Filter.Tendsto (seqVal (twoMulSeq a.1)) Filter.atTop (𝓝 0)
    rwa [hfun]⟩

/-- Doubling scales distances in $c_0 \cap \overline{\ell^\infty_+}$ by $2$. -/
theorem dist_twoMulVanishingSeq (a b : VanishingNonincreasingNonnegSeq) :
    dist (twoMulVanishingSeq a) (twoMulVanishingSeq b) = 2 * dist a b :=
  dist_twoMulSeq a.1 b.1

/-- Limit $P(a) = \lim_{n \to \infty} P_n(a|_{[n]}) \in \mathcal{M}$ for
$a \in c_0 \cap \overline{\ell^\infty_+}$. -/
noncomputable def limitGH (a : VanishingNonincreasingNonnegSeq) : GromovHausdorff.GHSpace :=
  Filter.limUnder Filter.atTop (fun n : ℕ ↦ powGHFinClosure (truncateSeq n a.1))

/-- Convergence $P_n(a|_{[n]}) \to P(a)$ in `GromovHausdorff.GHSpace`. -/
theorem tendsto_powGHFinClosure_limitGH (a : VanishingNonincreasingNonnegSeq) :
    Filter.Tendsto (fun n : ℕ ↦ powGHFinClosure (truncateSeq n a.1)) Filter.atTop
      (𝓝 (limitGH a)) := by
  dsimp only [limitGH]
  exact ((cauchySeq_powGHFinClosure_truncate_iff a.1).mpr a.2).tendsto_limUnder

/-- Limit distortion identity (Section 4, line 453): for all
$a, b \in c_0 \cap \overline{\ell^\infty_+}$,
$2\,d_{\mathrm{GH}}(P(a), P(b)) = \sup_{n \in \mathbb{N}} |a_n - b_n|$. -/
theorem two_mul_dist_limitGH (a b : VanishingNonincreasingNonnegSeq) :
    2 * dist (limitGH a) (limitGH b) = ⨆ n : ℕ, |seqVal a.1 n - seqVal b.1 n| := by
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ 2 * dist (powGHFinClosure (truncateSeq n a.1))
        (powGHFinClosure (truncateSeq n b.1)))
      Filter.atTop (𝓝 (2 * dist (limitGH a) (limitGH b))) :=
    ((tendsto_powGHFinClosure_limitGH a).dist (tendsto_powGHFinClosure_limitGH b)).const_mul 2
  have hfin : ∀ n : ℕ,
      2 * dist (powGHFinClosure (truncateSeq n a.1)) (powGHFinClosure (truncateSeq n b.1)) =
        ⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k| := by
    intro n
    rw [two_mul_dist_powGHFinClosure]
    simp only [truncateSeq_apply]
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ |seqVal a.1 k - seqVal b.1 k|) :=
    ⟨dist a.1 b.1, by rintro _ ⟨k, rfl⟩; exact abs_seqVal_sub_le_dist a.1 b.1 k⟩
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ ⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k|)
      Filter.atTop (𝓝 (⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k|)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hex : ∃ k₀ : ℕ, (⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k|) - ε <
        |seqVal a.1 k₀ - seqVal b.1 k₀| := by
      have hlt : (⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k|) - ε <
          ⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k| := sub_lt_self _ hε
      exact exists_lt_of_lt_ciSup hlt
    obtain ⟨k₀, hk₀⟩ := hex
    refine ⟨k₀ + 1, fun n hn ↦ ?_⟩
    let _ : Nonempty (Fin n) := ⟨⟨k₀, Nat.lt_of_succ_le hn⟩⟩
    have hupper : (⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k|) ≤
        ⨆ k : ℕ, |seqVal a.1 k - seqVal b.1 k| :=
      ciSup_le fun k ↦ le_ciSup (f := fun m : ℕ ↦ |seqVal a.1 m - seqVal b.1 m|) hbdd k
    have hlower : |seqVal a.1 k₀ - seqVal b.1 k₀| ≤
        ⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k| :=
      le_ciSup (f := fun k : Fin n ↦ |seqVal a.1 k - seqVal b.1 k|)
        (Set.toFinite _).bddAbove ⟨k₀, Nat.lt_of_succ_le hn⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper), neg_sub]
    linarith
  have hlim' : Filter.Tendsto (fun n : ℕ ↦ ⨆ k : Fin n, |seqVal a.1 k - seqVal b.1 k|)
      Filter.atTop (𝓝 (2 * dist (limitGH a) (limitGH b))) := by
    simpa only [hfin] using hlim
  exact tendsto_nhds_unique hlim' hrhs

/-- The isometric embedding $\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+} \to \mathcal{M}$
defined by $\mathfrak{P}(a) = P(2a)$ (equivalently $2 P(a)$). -/
noncomputable def embedGH (a : VanishingNonincreasingNonnegSeq) : GromovHausdorff.GHSpace :=
  limitGH (twoMulVanishingSeq a)

/-- Distance identity for `embedGH` (Theorem 1.1 / `\label{mthm}` on
$c_0 \cap \overline{\ell^\infty_+}$):
$d_{\mathrm{GH}}(\mathfrak{P}(a), \mathfrak{P}(b)) = \sup_{n \in \mathbb{N}} |a_n - b_n|$. -/
theorem dist_embedGH (a b : VanishingNonincreasingNonnegSeq) :
    dist (embedGH a) (embedGH b) = ⨆ n : ℕ, |seqVal a.1 n - seqVal b.1 n| := by
  have h := two_mul_dist_limitGH (twoMulVanishingSeq a) (twoMulVanishingSeq b)
  have hrhs : (⨆ n : ℕ, |seqVal (twoMulVanishingSeq a).1 n - seqVal (twoMulVanishingSeq b).1 n|) =
      2 * ⨆ n : ℕ, |seqVal a.1 n - seqVal b.1 n| := by
    rw [← dist_nonincreasingNonnegSeq_eq_ciSup (twoMulVanishingSeq a).1 (twoMulVanishingSeq b).1,
      ← dist_nonincreasingNonnegSeq_eq_ciSup a.1 b.1]
    exact dist_twoMulSeq a.1 b.1
  rw [hrhs] at h
  change 2 * dist (embedGH a) (embedGH b) = _ at h
  linarith

/-- Theorem 1.1 (`\label{mthm}`, on $c_0 \cap \overline{\ell^\infty_+}$): the map
$\mathfrak{P} : c_0 \cap \overline{\ell^\infty_+} \to \mathcal{M}$ is an isometric embedding
into the Gromov–Hausdorff space. -/
theorem isometry_embedGH : Isometry embedGH := by
  refine Isometry.of_dist_eq fun a b ↦ ?_
  rw [dist_embedGH, Subtype.dist_eq, dist_nonincreasingNonnegSeq_eq_ciSup a.1 b.1]

end Papers.arxiv_2610_34727
