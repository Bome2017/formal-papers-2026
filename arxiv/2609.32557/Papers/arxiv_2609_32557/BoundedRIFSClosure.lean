module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavjeet Singh, Vinay Kumar, S. K. Katiyar,
   "Recurrent Histopolating Fractal Functions", arXiv:2609.32557,
   https://arxiv.org/abs/2609.32557v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32557.BoundedRIFSAttractor

/-!
# Graph Closure Characterization and Continuous Case for Bounded RIFS Attractors

Establishes the full-interval graph closure characterization, right-endpoint sufficiency
criterion, continuous graph identification, and right-endpoint jump counterexample for bounded
recurrent iterated function system (RIFS) attractors from Section 3 of `arXiv:2609.32557v1`
(`RFH_Arxive.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on `Papers.arxiv_2609_32557.BoundedRIFSAttractor`:
- Necessary and sufficient criterion (`boundedRIFSAttractorUnion_eq_closure_graph_iff`) for the
  planar attractor union `⋃_{i=1}^N A_i` to equal `closure G(f)` on `[x_0, x_N]`: inclusion of
  the right-endpoint graph point `(x_N, f(x_N))` in `closure {(x, f(x)) : x ∈ [x_0, x_N)}`.
- Unconditional equality `⋃_{i=1}^N A_i = closure G(f)` whenever `l(N) = N`
  (`boundedRIFSAttractorUnion_eq_closure_graph_of_domRight_eq_last`), proved by iterating `L_N`
  from `x_{N-1}` toward the fixed point `x_N`.
- Componentwise and global exact graph equality `A_i = G_i(f)` and `⋃_{i=1}^N A_i = G(f)` when `f`
  is continuous on `[x_0, x_N]` (`boundedRIFSAttractor_eq_graph_of_continuous`).
- Genuine `N = 2` counterexample when `l(N) < N` (`rffAttractor_right_endpoint_counterexample`),
  where `(x_N, f(x_N))` lies at positive distance from `⋃_{i=1}^2 A_i`.

## Main declarations

- `Papers.arxiv_2609_32557.boundedRIFSAttractorUnion_eq_closure_graph_iff`
- `Papers.arxiv_2609_32557.boundedRIFSAttractorUnion_eq_closure_graph_of_domRight_eq_last`
- `Papers.arxiv_2609_32557.boundedRIFSAttractor_eq_graph_of_continuous`
- `Papers.arxiv_2609_32557.rffAttractor_right_endpoint_counterexample`

## Source correspondence

Corresponds to `arXiv:2609.32557v1` (version tag `v1` inferred from `SOURCE_LICENSE.txt`
publication date `2026-09-26`; `arxiv_metadata.json` absent;
`RFH_Arxive.tex`), Section 3:
- `\label{thm:rff-attractor}` (lines 533–546):
  `boundedRIFSAttractorUnion_eq_closure_graph_iff`,
  `boundedRIFSAttractorUnion_eq_closure_graph_of_domRight_eq_last`,
  `rffAttractor_right_endpoint_counterexample`.
- `\label{rem:continuous-rff-graph}` (lines 715–717):
  `boundedRIFSAttractor_eq_graph_of_continuous`.

## Formalization Notes

In `\label{thm:rff-attractor}`, the union `⋃_{i=1}^N A_i` of the unique recurrent IFS attractor
components always equals `closure {(x, f(x)) : x ∈ [x_0, x_N)}`
(`boundedRIFSAttractor_eq_closure_Ico`). When `l(N) < N`, the right endpoint `(x_N, f(x_N))` can
be an isolated jump point of the full graph `G(f)` on `[x_0, x_N]`, so `⋃_{i=1}^N A_i` equals
`closure G(f)` if and only if `(x_N, f(x_N)) ∈ closure {(x, f(x)) : x ∈ [x_0, x_N)}`
(`boundedRIFSAttractorUnion_eq_closure_graph_iff`, witnessed false in general by
`rffAttractor_right_endpoint_counterexample`, and proved unconditionally when `l(N) = N` in
`boundedRIFSAttractorUnion_eq_closure_graph_of_domRight_eq_last`). See
`README.md#formalization-notes`.
-/

public section

open scoped NNReal Topology

namespace Papers.arxiv_2609_32557

/-! ### Full-Graph Closure Characterization and `l(N) = N` Sufficiency -/

/-- Necessary and sufficient condition for the planar attractor union `⋃_{i=1}^N A_i` to coincide
with the closure of the full graph `G(f)` on `[x_0, x_N]`: the right-endpoint graph pair
`(x_N, f(x_N))` belongs to `closure {(x, f(x)) : x ∈ [x_0, x_N)}`. -/
theorem boundedRIFSAttractorUnion_eq_closure_graph_iff {N : ℕ} (P : RecurrentPartition N)
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1) :
    let hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
    let f := boundedRFF hα hq_bdd
    boundedRIFSAttractorUnion P hα hq_lip θ hθ_lt =
      closure {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ P.baseInterval),
        p = (x, evalBounded f ⟨x, hx⟩)} ↔
    (P.knot (Fin.last N), evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩) ∈
      closure {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ Set.Ico (P.knot 0) (P.knot (Fin.last N))),
        p = (x, evalBounded f ⟨x, Set.Ico_subset_Icc_self hx⟩)} := by
  have hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
  let f := boundedRFF hα hq_bdd
  dsimp only
  rw [(boundedRIFSAttractor_eq_closure_Ico P hα hq_lip θ hθ_lt).2]
  constructor
  · intro heq
    rw [heq]
    exact subset_closure ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _, rfl⟩
  · intro hmem
    apply Set.Subset.antisymm
    · refine closure_mono ?_
      rintro p ⟨x, hx, rfl⟩
      exact ⟨x, Set.Ico_subset_Icc_self hx, rfl⟩
    · refine isClosed_closure.closure_subset_iff.mpr ?_
      rintro p ⟨x, hx, rfl⟩
      by_cases htop : x = P.knot (Fin.last N)
      · subst htop
        exact hmem
      · exact subset_closure ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 htop⟩, rfl⟩

/-- Whenever `l(N) = N` (so `L_N(x_N) = x_N`), the right-endpoint graph point `(x_N, f(x_N))` is
approximated by iterates `L_N^n(x_{N-1}) ∈ [x_0, x_N)`, and the attractor union equals
`closure G(f)` unconditionally. -/
theorem boundedRIFSAttractorUnion_eq_closure_graph_of_domRight_eq_last {N : ℕ}
    (P : RecurrentPartition N) {α : Fin N → ℝ}
    {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1)
    (hlast : P.domRight ⟨N - 1, Nat.sub_lt P.pos Nat.one_pos⟩ = Fin.last N) :
    let hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
    let f := boundedRFF hα hq_bdd
    boundedRIFSAttractorUnion P hα hq_lip θ hθ_lt =
      closure {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ P.baseInterval),
        p = (x, evalBounded f ⟨x, hx⟩)} := by
  refine (boundedRIFSAttractorUnion_eq_closure_graph_iff P hα hq_lip θ hθ_lt).mpr ?_
  have hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
  let f := boundedRFF hα hq_bdd
  let iL : Fin N := ⟨N - 1, Nat.sub_lt P.pos Nat.one_pos⟩
  have hiL_succ : iL.succ = Fin.last N :=
    Fin.ext (by have := P.pos; change N - 1 + 1 = N; omega)
  have hiL_not_lt : ¬ iL.val + 1 < N := by
    have := P.pos
    change ¬ (N - 1 + 1 < N)
    omega
  have hxN_dom : P.knot (Fin.last N) ∈ P.recurrentDomain iL := by
    rw [P.recurrentDomain_def, hlast, Set.mem_Icc]
    exact ⟨P.strictMono_knot.monotone (Fin.le_last _), le_rfl⟩
  have hLxN : P.domainMap iL (P.knot (Fin.last N)) = P.knot (Fin.last N) := by
    have hR := P.domainMap_right iL
    rw [hlast, hiL_succ] at hR
    exact hR
  have hxN_half : P.domainMap iL (P.knot (Fin.last N)) ∈ P.halfOpenSubInterval iL := by
    rw [hLxN, P.halfOpenSubInterval_def]
    split_ifs
    rw [hiL_succ, Set.mem_Icc]
    exact ⟨P.strictMono_knot.monotone (Fin.le_last _), le_rfl⟩
  have hf_xN : evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩ =
      α iL * evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩ +
        q iL ⟨P.knot (Fin.last N), hxN_dom⟩ := by
    have heq :=
      boundedRFF_eq_of_mem_halfOpen hα hq_bdd iL ⟨P.knot (Fin.last N), hxN_dom⟩ hxN_half
    have hpt1 : (⟨P.domainMap iL (P.knot (Fin.last N)),
        P.halfOpenSubInterval_subset_baseInterval iL hxN_half⟩ : P.baseInterval) =
      ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩ := Subtype.ext hLxN
    rwa [hpt1] at heq
  let seq : ℕ → ℝ := Nat.rec (P.knot iL.castSucc) (fun _ x ↦ P.domainMap iL x)
  have hdom_le : P.domLeft iL ≤ iL.castSucc := by
    have hlt := Fin.lt_def.mp (P.dom_lt iL)
    rw [hlast] at hlt
    change (P.domLeft iL).val ≤ N - 1
    omega
  have hseq_ico : ∀ n : ℕ, seq n ∈ Set.Ico (P.knot iL.castSucc) (P.knot (Fin.last N)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨le_rfl, ?_⟩
      rw [← hiL_succ]
      exact P.strictMono_knot Fin.castSucc_lt_succ
    | succ k ih =>
      have hk_dom : seq k ∈ P.recurrentDomain iL := by
        rw [P.recurrentDomain_def, hlast, Set.mem_Icc]
        exact ⟨(P.strictMono_knot.monotone hdom_le).trans ih.1, ih.2.le⟩
      have hsub := P.mapsTo_domainMap iL hk_dom
      rw [P.subInterval_def, hiL_succ, Set.mem_Icc] at hsub
      refine ⟨hsub.1, lt_of_le_of_ne hsub.2 fun heq ↦ ?_⟩
      have hinj := (P.strictMono_domainMap iL).injective (heq.trans hLxN.symm)
      linarith [ih.2]
  have hseq_dom : ∀ n : ℕ, seq n ∈ P.recurrentDomain iL := fun n ↦ by
    rw [P.recurrentDomain_def, hlast, Set.mem_Icc]
    exact ⟨(P.strictMono_knot.monotone hdom_le).trans (hseq_ico n).1, (hseq_ico n).2.le⟩
  have hseq_base : ∀ n : ℕ, seq n ∈ Set.Ico (P.knot 0) (P.knot (Fin.last N)) := fun n ↦
    ⟨(P.strictMono_knot.monotone (Fin.zero_le _)).trans (hseq_ico n).1, (hseq_ico n).2⟩
  let len₀ := P.knot (Fin.last N) - P.knot iL.castSucc
  have hlen_nonneg : 0 ≤ len₀ := sub_nonneg.mpr (P.strictMono_knot.monotone (Fin.le_last _))
  have hdist_x : ∀ n : ℕ, P.knot (Fin.last N) - seq n = (P.scaleA iL) ^ n * len₀ := by
    intro n
    induction n with
    | zero => simp [seq, len₀]
    | succ k ih =>
      change P.knot (Fin.last N) - P.domainMap iL (seq k) = _
      conv_lhs => rw [← hLxN, P.domainMap_sub_domainMap iL, ih]
      ring
  let ρ : ℝ := max |α iL| (P.scaleA iL)
  have hρ_nonneg : 0 ≤ ρ := (abs_nonneg _).trans (le_max_left _ _)
  have hρ_lt : ρ < 1 := max_lt (hα iL) (P.scaleA_lt_one iL)
  let d₀ := |evalBounded f ⟨seq 0, Set.Ico_subset_Icc_self (hseq_base 0)⟩ -
    evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩|
  have hdist_y : ∀ n : ℕ,
      |evalBounded f ⟨seq n, Set.Ico_subset_Icc_self (hseq_base n)⟩ -
          evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩| ≤
        ρ ^ n * d₀ + (n : ℝ) * ρ ^ (n - 1) * (Q iL : ℝ) * len₀ := by
    intro n
    induction n with
    | zero => simp [d₀]
    | succ k ih =>
      have hsucc_half : P.domainMap iL (seq k) ∈ P.halfOpenSubInterval iL := by
        rw [P.halfOpenSubInterval_def]
        split_ifs
        rw [hiL_succ, Set.mem_Icc]
        exact ⟨(hseq_ico (k + 1)).1, (hseq_ico (k + 1)).2.le⟩
      have hself := boundedRFF_eq_of_mem_halfOpen hα hq_bdd iL ⟨seq k, hseq_dom k⟩ hsucc_half
      have hdiff_eq :
          evalBounded f ⟨seq (k + 1), Set.Ico_subset_Icc_self (hseq_base (k + 1))⟩ -
            evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩ =
          α iL * (evalBounded f ⟨seq k, Set.Ico_subset_Icc_self (hseq_base k)⟩ -
              evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩) +
            (q iL ⟨seq k, hseq_dom k⟩ - q iL ⟨P.knot (Fin.last N), hxN_dom⟩) := by
        have hpt_succ : (⟨P.domainMap iL (seq k),
            P.halfOpenSubInterval_subset_baseInterval iL hsucc_half⟩ : P.baseInterval) =
          ⟨seq (k + 1), Set.Ico_subset_Icc_self (hseq_base (k + 1))⟩ := rfl
        rw [hpt_succ] at hself
        conv_lhs => rw [hself, hf_xN]
        ring
      have hq_lip_k : |q iL ⟨seq k, hseq_dom k⟩ - q iL ⟨P.knot (Fin.last N), hxN_dom⟩| ≤
          (Q iL : ℝ) * (P.knot (Fin.last N) - seq k) := by
        have h1 : |q iL ⟨seq k, hseq_dom k⟩ - q iL ⟨P.knot (Fin.last N), hxN_dom⟩| ≤
            (Q iL : ℝ) * |seq k - P.knot (Fin.last N)| := by
          simpa [Real.dist_eq, Subtype.dist_eq] using
            (hq_lip iL).dist_le_mul ⟨seq k, hseq_dom k⟩ ⟨P.knot (Fin.last N), hxN_dom⟩
        rwa [abs_sub_comm (seq k), abs_of_pos (sub_pos.mpr (hseq_ico k).2)] at h1
      have hk_pow : (k : ℝ) * ρ ^ (k - 1) * ρ = (k : ℝ) * ρ ^ k := by
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ']
          ring
      calc
        |evalBounded f ⟨seq (k + 1), Set.Ico_subset_Icc_self (hseq_base (k + 1))⟩ -
            evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩|
          ≤ |α iL| * |evalBounded f ⟨seq k, Set.Ico_subset_Icc_self (hseq_base k)⟩ -
                evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩| +
              |q iL ⟨seq k, hseq_dom k⟩ - q iL ⟨P.knot (Fin.last N), hxN_dom⟩| := by
            rw [hdiff_eq, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ ρ * (ρ ^ k * d₀ + (k : ℝ) * ρ ^ (k - 1) * (Q iL : ℝ) * len₀) +
              (Q iL : ℝ) * (ρ ^ k * len₀) := by
            refine add_le_add (mul_le_mul (le_max_left _ _) ih (abs_nonneg _) hρ_nonneg)
              (hq_lip_k.trans ?_)
            rw [hdist_x k]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (P.scaleA_pos iL).le (le_max_right _ _) k) hlen_nonneg) (Q iL).2
        _ = ρ ^ (k + 1) * d₀ +
              ((k + 1 : ℕ) : ℝ) * ρ ^ ((k + 1) - 1) * (Q iL : ℝ) * len₀ := by
            calc
              ρ * (ρ ^ k * d₀ + (k : ℝ) * ρ ^ (k - 1) * (Q iL : ℝ) * len₀) +
                  (Q iL : ℝ) * (ρ ^ k * len₀)
                = ρ ^ k * ρ * d₀ +
                    ((k : ℝ) * ρ ^ (k - 1) * ρ + ρ ^ k) * (Q iL : ℝ) * len₀ := by ring
              _ = _ := by
                rw [pow_succ', hk_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
                ring
  have hpoly_lim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ρ ^ (n - 1)) Filter.atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hshift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ρ ^ ((n + 1) - 1)) =
        fun n : ℕ ↦ (n : ℝ) * ρ ^ n + ρ ^ n := by
      ext n
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_one_mul]
    rw [hshift]
    simpa using (tendsto_self_mul_const_pow_of_lt_one hρ_nonneg hρ_lt).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt)
  have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝 (P.knot (Fin.last N))) := by
    have hsub : seq = fun n : ℕ ↦ P.knot (Fin.last N) - (P.scaleA iL) ^ n * len₀ :=
      funext fun n ↦ by linarith [hdist_x n]
    rw [hsub]
    simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (P.scaleA_pos iL).le
        (P.scaleA_lt_one iL)).mul_const len₀)
  have hy_lim : Filter.Tendsto
      (fun n : ℕ ↦ evalBounded f ⟨seq n, Set.Ico_subset_Icc_self (hseq_base n)⟩) Filter.atTop
      (𝓝 (evalBounded f ⟨P.knot (Fin.last N), P.knot_mem_baseInterval _⟩)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ ρ ^ n * d₀ + (n : ℝ) * ρ ^ (n - 1) * (Q iL : ℝ) * len₀)
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
    · simpa only [Real.dist_eq] using hdist_y n
    · simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).mul_const d₀).add
        ((hpoly_lim.mul_const (Q iL : ℝ)).mul_const len₀)
  exact mem_closure_of_tendsto (hseq_lim.prodMk_nhds hy_lim)
    (Filter.Eventually.of_forall fun n ↦ ⟨seq n, hseq_base n, rfl⟩)

/-! ### Continuous Graph Identification -/

private lemma closure_graph_Ico_eq_graph_Icc_of_continuous {N : ℕ} (P : RecurrentPartition N)
    {g : BoundedOnInterval P} (hg : Continuous (evalBounded g)) {a b : ℝ} (hab : a < b)
    (hsub : Set.Icc a b ⊆ P.baseInterval) :
    closure {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ Set.Ico a b),
      p = (x, evalBounded g ⟨x, hsub (Set.Ico_subset_Icc_self hx)⟩)} =
    {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ Set.Icc a b), p = (x, evalBounded g ⟨x, hsub hx⟩)} := by
  let ψ : Set.Icc a b → ℝ × ℝ := fun x ↦ (x.1, evalBounded g ⟨x.1, hsub x.2⟩)
  have hψ_cont : Continuous ψ :=
    continuous_subtype_val.prodMk (hg.comp (continuous_subtype_val.subtype_mk _))
  have hrng_eq : {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ Set.Icc a b),
      p = (x, evalBounded g ⟨x, hsub hx⟩)} = Set.range ψ := by
    ext p
    simp [ψ, eq_comm]
  have hcl : IsClosed {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ Set.Icc a b),
      p = (x, evalBounded g ⟨x, hsub hx⟩)} := by
    rw [hrng_eq]
    have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (isCompact_range hψ_cont).isClosed
  apply Set.Subset.antisymm
  · refine hcl.closure_subset_iff.mpr ?_
    rintro p ⟨x, hx, rfl⟩
    exact ⟨x, Set.Ico_subset_Icc_self hx, rfl⟩
  · rintro p ⟨x, hx, rfl⟩
    by_cases hxb : x = b
    · subst x
      let seq : ℕ → ℝ := fun n ↦ b - (b - a) / (n + 2 : ℝ)
      have hlen_pos : 0 < b - a := sub_pos.mpr hab
      have hseq_ico : ∀ n : ℕ, seq n ∈ Set.Ico a b := fun n ↦ by
        have hn_pos : (0 : ℝ) < n + 2 := by positivity
        have hn_gt : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv_lt : (b - a) / (n + 2 : ℝ) < b - a := (div_lt_iff₀ hn_pos).mpr (by nlinarith)
        have hdiv_pos := div_pos hlen_pos hn_pos
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_lim : Filter.Tendsto seq Filter.atTop (𝓝 b) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (b - a) / (n + 2 : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
        simpa [seq] using tendsto_const_nhds.sub h0
      have hpair_lim : Filter.Tendsto
          (fun n : ℕ ↦
            (seq n, evalBounded g ⟨seq n, hsub (Set.Ico_subset_Icc_self (hseq_ico n))⟩))
          Filter.atTop (𝓝 (b, evalBounded g ⟨b, hsub ⟨hab.le, le_rfl⟩⟩)) :=
        hseq_lim.prodMk_nhds ((hg.tendsto _).comp (tendsto_subtype_rng.mpr hseq_lim))
      exact mem_closure_of_tendsto hpair_lim
        (Filter.Eventually.of_forall fun n ↦ ⟨seq n, hseq_ico n, rfl⟩)
    · exact subset_closure ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩, rfl⟩

/-- When the bounded recurrent fractal function `f` is continuous on `I = [x_0, x_N]`, each
attractor component `A_i` projects to the closed subinterval graph
`G_i(f) = {(x, f(x)) : x ∈ I_i}`, and the union `⋃_{i=1}^N A_i` equals the exact graph
`G(f) = {(x, f(x)) : x ∈ I}`. -/
theorem boundedRIFSAttractor_eq_graph_of_continuous {N : ℕ} (P : RecurrentPartition N)
    {α : Fin N → ℝ} {q : ∀ i : Fin N, P.recurrentDomain i → ℝ} {Q : Fin N → ℝ≥0}
    (hα : ∀ i : Fin N, |α i| < 1) (hq_lip : ∀ i : Fin N, LipschitzWith (Q i) (q i))
    (θ : ℝ) [Fact (0 < θ)] (hθ_lt : maxScaleA P + θ * maxLipQ P Q < 1)
    (hf_cont :
      Continuous (evalBounded (boundedRFF hα (exists_bound_of_lipschitzWith P q Q hq_lip)))) :
    let hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
    let f := boundedRFF hα hq_bdd
    (∀ i : Fin N,
      (fun u ↦ (u.toProd.1.1, u.toProd.2)) ''
        (boundedRIFSAttractor P hα hq_lip θ hθ_lt i :
          Set (Dynamics.WeightedSkewProd (P.subInterval i) ℝ θ)) =
      {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ P.subInterval i),
        p = (x, evalBounded f ⟨x, P.subInterval_subset_baseInterval i hx⟩)}) ∧
    boundedRIFSAttractorUnion P hα hq_lip θ hθ_lt =
      {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ P.baseInterval),
        p = (x, evalBounded f ⟨x, hx⟩)} := by
  obtain ⟨hcomp, hunion⟩ := boundedRIFSAttractor_eq_closure_Ico P hα hq_lip θ hθ_lt
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hcomp i]
    exact closure_graph_Ico_eq_graph_Icc_of_continuous P hf_cont
      (P.strictMono_knot Fin.castSucc_lt_succ) (P.subInterval_subset_baseInterval i)
  · rw [hunion]
    exact closure_graph_Ico_eq_graph_Icc_of_continuous P hf_cont
      (P.strictMono_knot (Fin.lt_def.mpr P.pos)) Set.Subset.rfl

/-! ### Right-Endpoint Jump Counterexample When `l(N) < N` -/

/-- Counterexample showing that when `l(N) < N`, the planar attractor union `⋃_{i=1}^N A_i` need
not contain `(x_N, f(x_N))` and therefore need not equal `closure G(f)` on `[x_0, x_N]`: for
`N = 2`, `x = (0, 3/4, 1)`, `J_1 = [0, 1]`, `J_2 = [0, 3/4]`, `α_1 = 0`, `α_2 = 1/2`, `q_1 = 0`,
and `q_2(t) = t + 1` (`Q = 1 > 0`, `θ = 1/8 < (1 - a)/Q = 1/4`), `(1, f(1)) = (1, 9/4)` lies at
positive distance from `⋃_{i=1}^2 A_i = closure {(x, f(x)) : x ∈ [0, 1)}`. -/
theorem rffAttractor_right_endpoint_counterexample :
    ∃ (P : RecurrentPartition 2) (α : Fin 2 → ℝ) (q : ∀ i : Fin 2, P.recurrentDomain i → ℝ)
      (Q : Fin 2 → ℝ≥0) (hα : ∀ i : Fin 2, |α i| < 1)
      (hq_lip : ∀ i : Fin 2, LipschitzWith (Q i) (q i))
      (hQ_pos : 0 < maxLipQ P Q) (θ : ℝ) (_ : Fact (0 < θ))
      (hθ_lt : θ < (1 - maxScaleA P) / maxLipQ P Q),
      let hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
      let f := boundedRFF hα hq_bdd
      let hθ_sum := maxScaleA_add_mul_maxLipQ_lt_one P hQ_pos hθ_lt
      (P.knot (Fin.last 2), evalBounded f ⟨P.knot (Fin.last 2), P.knot_mem_baseInterval _⟩) ∉
          boundedRIFSAttractorUnion P hα hq_lip θ hθ_sum ∧
        boundedRIFSAttractorUnion P hα hq_lip θ hθ_sum ≠
          closure {p : ℝ × ℝ | ∃ (x : ℝ) (hx : x ∈ P.baseInterval),
            p = (x, evalBounded f ⟨x, hx⟩)} := by
  let P : RecurrentPartition 2 := {
    pos := by norm_num
    knot := ![0, 3 / 4, 1]
    strictMono_knot := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab <;> norm_num
    domLeft := fun _ ↦ 0
    domRight := fun i ↦ if i = 0 then 2 else 1
    dom_lt := fun i ↦ by fin_cases i <;> decide
    strict_contraction_length := fun i ↦ by fin_cases i <;> norm_num }
  have hk0 : P.knot 0 = 0 := rfl
  have hk_last : P.knot (Fin.last 2) = 1 := rfl
  have hmem_base : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ∈ P.baseInterval := fun _ h0 h1 ↦ ⟨h0, h1⟩
  let α : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
  let q : ∀ i : Fin 2, P.recurrentDomain i → ℝ := fun i t ↦ if i = 0 then 0 else t.1 + 1
  let Q : Fin 2 → ℝ≥0 := fun i ↦ if i = 0 then 0 else 1
  have hα : ∀ i : Fin 2, |α i| < 1 := fun i ↦ by fin_cases i <;> norm_num [α]
  have hq_lip : ∀ i : Fin 2, LipschitzWith (Q i) (q i) := fun i ↦ by
    fin_cases i
    · intro s t
      simp [q, Q]
    · refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      simp [q, Q, Real.dist_eq, Subtype.dist_eq]
  have ha_le : maxScaleA P ≤ 3 / 4 := by
    refine (Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_
    fin_cases i <;> (rw [P.scaleA_def, P.stepSize_def, P.domainLength_def]; norm_num [P])
  have hQ_eq : maxLipQ P Q = 1 := by
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [Q]
    · simpa [Q] using lipQ_le_maxLipQ P Q 1
  have hQ_pos : 0 < maxLipQ P Q := by linarith
  let hθ_fact : Fact (0 < (1 / 8 : ℝ)) := ⟨by norm_num⟩
  have hθ_lt : (1 / 8 : ℝ) < (1 - maxScaleA P) / maxLipQ P Q := by
    rw [hQ_eq, div_one]
    linarith
  refine ⟨P, α, q, Q, hα, hq_lip, hQ_pos, 1 / 8, hθ_fact, hθ_lt, ?_⟩
  have hq_bdd := exists_bound_of_lipschitzWith P q Q hq_lip
  let f := boundedRFF hα hq_bdd
  let hθ_sum := maxScaleA_add_mul_maxLipQ_lt_one P hQ_pos hθ_lt
  have hnot_mem :
      (P.knot (Fin.last 2), evalBounded f ⟨P.knot (Fin.last 2), P.knot_mem_baseInterval _⟩) ∉
        boundedRIFSAttractorUnion P hα hq_lip (1 / 8) hθ_sum := by
    rw [(boundedRIFSAttractor_eq_closure_Ico P hα hq_lip (1 / 8) hθ_sum).2]
    have hL0_eq : ∀ x : ℝ, P.domainMap 0 x = (3 / 4) * x := fun x ↦ by
      rw [P.domainMap_def, P.scaleA_def, P.shiftB_def, P.stepSize_def, P.domainLength_def]
      simp only [P]
      norm_num
    have hL1_eq : ∀ x : ℝ, P.domainMap 1 x = (1 / 3) * x + 3 / 4 := fun x ↦ by
      rw [P.domainMap_def, P.scaleA_def, P.shiftB_def, P.stepSize_def, P.domainLength_def]
      simp only [P]
      norm_num
    have hf_left : ∀ (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) (3 / 4)),
        evalBounded f ⟨x, hmem_base x hx.1 (by linarith [hx.2])⟩ = 0 := fun x hx ↦ by
      have ht_dom : (4 / 3) * x ∈ P.recurrentDomain 0 := by
        rw [P.recurrentDomain_def, Set.mem_Icc]
        change 0 ≤ 4 / 3 * x ∧ 4 / 3 * x ≤ 1
        constructor <;> linarith [hx.1, hx.2]
      have hL_t : P.domainMap 0 ((4 / 3) * x) = x := by rw [hL0_eq]; ring
      have hhalf : P.domainMap 0 ((4 / 3) * x) ∈ P.halfOpenSubInterval 0 := by
        rw [hL_t, P.halfOpenSubInterval_def]
        exact hx
      have hpt : (⟨P.domainMap 0 ((4 / 3) * x),
          P.halfOpenSubInterval_subset_baseInterval 0 hhalf⟩ : P.baseInterval) =
        ⟨x, hmem_base x hx.1 (by linarith [hx.2])⟩ := Subtype.ext hL_t
      rw [← hpt, boundedRFF_eq_of_mem_halfOpen hα hq_bdd 0 ⟨(4 / 3) * x, ht_dom⟩ hhalf]
      simp [α, q]
    have hf_right_ico : ∀ (x : ℝ) (hx : x ∈ Set.Ico (3 / 4 : ℝ) 1),
        evalBounded f ⟨x, hmem_base x (by linarith [hx.1]) hx.2.le⟩ = 3 * x - 5 / 4 :=
      fun x hx ↦ by
        have ht_ico : 3 * (x - 3 / 4) ∈ Set.Ico (0 : ℝ) (3 / 4) :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have ht_dom : 3 * (x - 3 / 4) ∈ P.recurrentDomain 1 := by
          rw [P.recurrentDomain_def, Set.mem_Icc]
          exact Set.Ico_subset_Icc_self ht_ico
        have hL_t : P.domainMap 1 (3 * (x - 3 / 4)) = x := by rw [hL1_eq]; ring
        have hhalf : P.domainMap 1 (3 * (x - 3 / 4)) ∈ P.halfOpenSubInterval 1 := by
          rw [hL_t, P.halfOpenSubInterval_def]
          exact ⟨hx.1, hx.2.le⟩
        have hpt : (⟨P.domainMap 1 (3 * (x - 3 / 4)),
            P.halfOpenSubInterval_subset_baseInterval 1 hhalf⟩ : P.baseInterval) =
          ⟨x, hmem_base x (by linarith [hx.1]) hx.2.le⟩ := Subtype.ext hL_t
        rw [← hpt, boundedRFF_eq_of_mem_halfOpen hα hq_bdd 1 ⟨3 * (x - 3 / 4), ht_dom⟩ hhalf,
          hf_left (3 * (x - 3 / 4)) ht_ico]
        simp only [Fin.reduceEq, ↓reduceIte, α, q]
        ring
    have hf_34 : evalBounded f ⟨3 / 4, P.knot_mem_baseInterval 1⟩ = 1 := by
      have hpt : (⟨3 / 4, P.knot_mem_baseInterval 1⟩ : P.baseInterval) =
        ⟨3 / 4, hmem_base (3 / 4) (by norm_num) (by norm_num)⟩ := rfl
      rw [hpt, hf_right_ico (3 / 4) ⟨le_rfl, by norm_num⟩]
      norm_num
    have hf_1 :
        evalBounded f ⟨P.knot (Fin.last 2), P.knot_mem_baseInterval (Fin.last 2)⟩ = 9 / 4 := by
      have ht_dom : (3 / 4 : ℝ) ∈ P.recurrentDomain 1 := by
        rw [P.recurrentDomain_def, Set.mem_Icc]
        change (0 : ℝ) ≤ 3 / 4 ∧ (3 / 4 : ℝ) ≤ 3 / 4
        norm_num
      have hL_t : P.domainMap 1 (3 / 4) = P.knot (Fin.last 2) := by
        rw [hL1_eq]
        change (1 / 3 : ℝ) * (3 / 4) + 3 / 4 = 1
        norm_num
      have hhalf : P.domainMap 1 (3 / 4) ∈ P.halfOpenSubInterval 1 := by
        rw [hL_t, P.halfOpenSubInterval_def]
        change (3 / 4 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
        norm_num
      have hpt : (⟨P.domainMap 1 (3 / 4),
          P.halfOpenSubInterval_subset_baseInterval 1 hhalf⟩ : P.baseInterval) =
        ⟨P.knot (Fin.last 2), P.knot_mem_baseInterval (Fin.last 2)⟩ := Subtype.ext hL_t
      rw [← hpt, boundedRFF_eq_of_mem_halfOpen hα hq_bdd 1 ⟨3 / 4, ht_dom⟩ hhalf, hf_34]
      simp only [Fin.reduceEq, ↓reduceIte, α, q]
      norm_num
    rw [hf_1, Metric.mem_closure_iff]
    push Not
    refine ⟨1 / 2, by norm_num, ?_⟩
    rintro p ⟨x, hx_ico, rfl⟩
    rw [hk0, hk_last] at hx_ico
    obtain ⟨hx0, hx1⟩ := hx_ico
    have hval_le : evalBounded f ⟨x, Set.Ico_subset_Icc_self ⟨hx0, hx1⟩⟩ ≤ 7 / 4 := by
      by_cases hx34 : x < 3 / 4
      · rw [hf_left x ⟨hx0, hx34⟩]
        norm_num
      · push Not at hx34
        rw [hf_right_ico x ⟨hx34, hx1⟩]
        linarith
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine le_trans ?_ (le_max_right _ _)
    dsimp only
    rw [abs_of_pos (by linarith)]
    linarith
  refine ⟨hnot_mem, fun heq ↦ hnot_mem ?_⟩
  rw [heq]
  exact subset_closure ⟨P.knot (Fin.last 2), P.knot_mem_baseInterval _, rfl⟩

end Papers.arxiv_2609_32557
