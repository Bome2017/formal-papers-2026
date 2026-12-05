module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Canel, "A Metric Extension Theorem",
   arXiv:2610.00344, https://arxiv.org/abs/2610.00344. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00344.BridgeAndDominating

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Sequences

/-!
# Chain Excess, Zero-Gap Merging, and Diagonalization Sequence

This module sets up finite `R`-chains across non-`R` gaps in a compact metrizable space `X`
with a closed equivalence relation `R ⊆ X × X`, a continuous family of fiberwise metrics
`d : R → ℝ`, a continuous extension `dHat : C(X × X, ℝ)`, and a compatible quotient metric
`r₀` on `X / R`. By merging zero-gap consecutive `R`-pairs and passing to convergent subsequences
on `X`, it constructs for each threshold `η > 0` a strictly positive antitone sequence `c : ℕ → ℝ`
preventing any chain with excess `≥ η` from having all its gaps dominated by a permutation of `c`.

## Main declarations

- `Papers.arxiv_2610_00344.chainGap`: quotient-metric gap `r₀ [v j] [u (j + 1)]`.
- `Papers.arxiv_2610_00344.chainExcess`: net fiberwise-distance excess of a finite chain of
  `R`-pairs `(u_i, v_i)` (`i : Fin (k + 1)`) with `(u_0, v_k) ∈ R` over the fiberwise distances
  `d(u_i, v_i)` and nonnegative gap extensions `max (dHat (v_j, u_{j+1})) 0`.
- `Papers.arxiv_2610_00344.exists_dominating_seq_for_eta`: for each `η > 0`, constructs a
  strictly positive sequence `c : ℕ → ℝ` obstructing chains with `η ≤ chainExcess` whose gaps
  can be sorted below `c (j + 1)`.

## Source correspondence

- Preprint: `main.tex` (`arXiv:2610.00344`).
- Chain-reduction infrastructure supporting the repaired proof of `\label{thm:maintheorem}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Topology PaperLib

namespace Papers.arxiv_2610_00344

section ChainReduction

/-- Quotient-metric gap `r₀ [v j] [u (j + 1)]` between consecutive `R`-pairs in a chain. -/
def chainGap {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)}
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    {k : ℕ} (u v : Fin (k + 1) → X) (j : Fin k) : ℝ :=
  r₀ ⟦v j.castSucc⟧ ⟦u j.succ⟧

/-- Definitional unfolding of `chainGap`. -/
lemma chainGap_def {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)}
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    {k : ℕ} (u v : Fin (k + 1) → X) (j : Fin k) :
    chainGap r₀ u v j = r₀ ⟦v j.castSucc⟧ ⟦u j.succ⟧ :=
  rfl

/-- Net excess `d(u 0, v k) - ∑ i, d(u i, v i) - ∑ j, max (dHat (v j, u (j + 1))) 0` of a chain
of `R`-pairs `(u i, v i)` with `(u 0, v k) ∈ R`. -/
def chainExcess {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    (d : R → ℝ) (dHat : C(X × X, ℝ))
    {k : ℕ} {u v : Fin (k + 1) → X} (hR : ∀ i : Fin (k + 1), (u i, v i) ∈ R)
    (hEnd : (u 0, v (Fin.last k)) ∈ R) : ℝ :=
  d ⟨(u 0, v (Fin.last k)), hEnd⟩ - (∑ i : Fin (k + 1), d ⟨(u i, v i), hR i⟩) -
    ∑ j : Fin k, max (dHat (v j.castSucc, u j.succ)) 0

/-- Definitional unfolding of `chainExcess`. -/
lemma chainExcess_def {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    (d : R → ℝ) (dHat : C(X × X, ℝ))
    {k : ℕ} {u v : Fin (k + 1) → X} (hR : ∀ i : Fin (k + 1), (u i, v i) ∈ R)
    (hEnd : (u 0, v (Fin.last k)) ∈ R) :
    chainExcess d dHat hR hEnd =
      d ⟨(u 0, v (Fin.last k)), hEnd⟩ - (∑ i : Fin (k + 1), d ⟨(u i, v i), hR i⟩) -
        ∑ j : Fin k, max (dHat (v j.castSucc, u j.succ)) 0 :=
  rfl

/-- A single-pair chain has zero excess. -/
@[simp]
lemma chainExcess_zero {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    (d : R → ℝ) (dHat : C(X × X, ℝ))
    {u v : Fin 1 → X} (hR : ∀ i : Fin 1, (u i, v i) ∈ R)
    (hEnd : (u 0, v (Fin.last 0)) ∈ R) :
    chainExcess d dHat hR hEnd = 0 := by
  simp [chainExcess]

private lemma tendsto_fin_sum {n : ℕ} {f : ℕ → Fin n → ℝ} {g : Fin n → ℝ}
    (hf : ∀ i : Fin n, Tendsto (fun m ↦ f m i) atTop (𝓝 (g i))) :
    Tendsto (fun m ↦ ∑ i : Fin n, f m i) atTop (𝓝 (∑ i : Fin n, g i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Fin.sum_univ_castSucc]
    exact Tendsto.add (ih (fun i ↦ hf i.castSucc)) (hf (Fin.last n))

private lemma dominatedBy_comp_emb {m k : ℕ} {c : ℕ → ℝ} (hc : Antitone c)
    {g : Fin (k + 1) → ℝ} (hg : ∃ σ : Fin (k + 1) ≃ Fin (k + 1),
      ∀ j : Fin (k + 1), g (σ j) ≤ c (j.1 + 1))
    (f : Fin m ↪ Fin (k + 1)) :
    ∃ τ : Fin m ≃ Fin m, ∀ i : Fin m, g (f (τ i)) ≤ c (i.1 + 1) := by
  obtain ⟨σ, hσ⟩ := hg
  let h : Fin m ↪ Fin (k + 1) := f.trans σ.symm.toEmbedding
  let s : Finset (Fin (k + 1)) := Finset.univ.map h
  have hs_card : s.card = m := by simp [s]
  let emb : Fin m ↪o Fin (k + 1) := s.orderEmbOfFin hs_card
  have hemb_mem : ∀ i : Fin m, emb i ∈ s := fun i ↦
    Finset.orderEmbOfFin_mem s hs_card i
  have hτ_exists : ∀ i : Fin m, ∃ j : Fin m, h j = emb i := fun i ↦ by
    simpa [s] using hemb_mem i
  choose τ_fn hτ_fn using hτ_exists
  have hτ_inj : Function.Injective τ_fn := fun a b hab ↦ by
    apply emb.injective
    rw [← hτ_fn a, ← hτ_fn b, hab]
  let τ : Fin m ≃ Fin m := Equiv.ofBijective τ_fn (Finite.injective_iff_bijective.mp hτ_inj)
  refine ⟨τ, fun i ↦ ?_⟩
  have h1 : σ (emb i) = f (τ i) := by
    have hfi : σ.symm (f (τ i)) = emb i := hτ_fn i
    exact (congrArg σ hfi).symm.trans (σ.apply_symm_apply (f (τ i)))
  have h2 : i.1 ≤ (emb i).1 := by
    suffices ∀ n (x : Fin m), x.1 = n → n ≤ (emb x).1 from this i.1 i rfl
    intro n
    induction n with
    | zero => intro x _; exact Nat.zero_le _
    | succ n ih =>
      intro x hx
      have hlt : (⟨n, by omega⟩ : Fin m) < x := Fin.mk_lt_mk.mpr (by omega)
      have hle : n ≤ (emb ⟨n, by omega⟩).1 := ih ⟨n, by omega⟩ rfl
      have hlt2 : (emb ⟨n, by omega⟩).1 < (emb x).1 := emb.strictMono hlt
      omega
  have h3 : c ((emb i).1 + 1) ≤ c (i.1 + 1) := hc (Nat.add_le_add_right h2 1)
  rw [← h1]
  exact (hσ (emb i)).trans h3

private lemma sum_fin_succ_merge {m : ℕ} (f : Fin (m + 2) → ℝ) (j₀ : Fin (m + 1))
    (val : ℝ) :
    (∑ i : Fin (m + 1),
        if i.1 < j₀.1 then f i.castSucc else if i = j₀ then val else f i.succ) +
      (f j₀.castSucc + f j₀.succ) =
    (∑ i : Fin (m + 2), f i) + val := by
  let g : Fin (m + 1) → ℝ := fun i ↦
    if i.1 < j₀.1 then f i.castSucc else if i = j₀ then val else f i.succ
  have hg_split : (∑ i : Fin (m + 1), g i) = val + ∑ k : Fin m, g (j₀.succAbove k) := by
    rw [Fin.sum_univ_succAbove g j₀]
    have hj₀ : g j₀ = val := by simp [g]
    rw [hj₀]
  let h : Fin (m + 1) → ℝ := fun i ↦ f (j₀.castSucc.succAbove i)
  have hf_split : (∑ i : Fin (m + 2), f i) =
      f j₀.castSucc + f j₀.succ + ∑ k : Fin m, h (j₀.succAbove k) := by
    rw [Fin.sum_univ_succAbove f j₀.castSucc]
    change f j₀.castSucc + ∑ i : Fin (m + 1), h i = _
    rw [Fin.sum_univ_succAbove h j₀]
    have hj₀h : h j₀ = f j₀.succ := by
      dsimp only [h]
      rw [Fin.succAbove_of_le_castSucc j₀.castSucc j₀ le_rfl]
    rw [hj₀h]
    ring
  have hterm : ∀ k : Fin m, g (j₀.succAbove k) = h (j₀.succAbove k) := fun k ↦ by
    dsimp only [g, h]
    rcases lt_or_ge k.1 j₀.1 with hlt | hge
    · have hcs : k.castSucc < j₀ := hlt
      have hsa : j₀.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt j₀ k hcs
      have hcs2 : (k.castSucc : Fin (m + 1)).castSucc < j₀.castSucc := hlt
      have hsa2 : j₀.castSucc.succAbove k.castSucc = k.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt j₀.castSucc k.castSucc hcs2
      rw [hsa, hsa2]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact h1 (by simp; omega)
      · exfalso; exact h1 (by simp; omega)
    · have hle : j₀ ≤ k.castSucc := Fin.mk_le_mk.mpr hge
      have hsa : j₀.succAbove k = k.succ := Fin.succAbove_of_le_castSucc j₀ k hle
      have hne : j₀.succAbove k ≠ j₀ := Fin.succAbove_ne j₀ k
      have hle2 : j₀.castSucc ≤ k.succ.castSucc :=
        Fin.mk_le_mk.mpr (by simp; omega)
      have hsa2 : j₀.castSucc.succAbove k.succ = k.succ.succ :=
        Fin.succAbove_of_le_castSucc j₀.castSucc k.succ hle2
      rw [hsa, hsa2]
      split_ifs with h1 h2
      · exfalso; simp at h1; omega
      · exfalso; exact hne (hsa ▸ h2)
      · rfl
  have hsum_eq : (∑ k : Fin m, g (j₀.succAbove k)) = ∑ k : Fin m, h (j₀.succAbove k) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  change (∑ i : Fin (m + 1), g i) + (f j₀.castSucc + f j₀.succ) =
    (∑ i : Fin (m + 2), f i) + val
  linarith

private lemma merge_chain_step {X : Type*} [TopologicalSpace X] {R : Set (X × X)}
    {hRe : Equivalence (fun x y ↦ (x, y) ∈ R)} (d : R → ℝ)
    (hd : IsContinuousFiberwiseMetric hRe d) (dHat : C(X × X, ℝ))
    (hdHat : ∀ (x y : X) (hxy : (x, y) ∈ R), dHat (x, y) = d ⟨(x, y), hxy⟩)
    {m : ℕ} {u v : Fin (m + 2) → X} (hR : ∀ i : Fin (m + 2), (u i, v i) ∈ R)
    (hEnd : (u 0, v (Fin.last (m + 1))) ∈ R) (j₀ : Fin (m + 1))
    (hj₀ : (v j₀.castSucc, u j₀.succ) ∈ R) :
    ∃ u' v' : Fin (m + 1) → X, ∃ hR' : ∀ i : Fin (m + 1), (u' i, v' i) ∈ R,
      ∃ hEnd' : (u' 0, v' (Fin.last m)) ∈ R,
        chainExcess d dHat hR hEnd ≤ chainExcess d dHat hR' hEnd' ∧
        (∀ j : Fin m, (v' j.castSucc, u' j.succ) =
          (v (j₀.succAbove j).castSucc, u (j₀.succAbove j).succ)) := by
  let u' : Fin (m + 1) → X := fun i ↦ if i.1 ≤ j₀.1 then u i.castSucc else u i.succ
  let v' : Fin (m + 1) → X := fun i ↦ if i.1 < j₀.1 then v i.castSucc else v i.succ
  have hR' : ∀ i : Fin (m + 1), (u' i, v' i) ∈ R := fun i ↦ by
    dsimp only [u', v']
    rcases lt_trichotomy i.1 j₀.1 with hlt | heq | hgt
    · simp only [hlt.le, ↓reduceIte, hlt]
      exact hR i.castSucc
    · have hij : i = j₀ := Fin.ext heq
      subst hij
      simp only [le_rfl, ↓reduceIte, lt_irrefl]
      exact hRe.trans (hR i.castSucc) (hRe.trans hj₀ (hR i.succ))
    · simp only [hgt.not_ge, ↓reduceIte, hgt.asymm]
      exact hR i.succ
  have hu0 : u' 0 = u 0 := by
    simp [u']
  have hvlast : v' (Fin.last m) = v (Fin.last (m + 1)) := by
    dsimp only [v']
    split_ifs with h
    · exfalso; simp at h; omega
    · rfl
  have hEnd' : (u' 0, v' (Fin.last m)) ∈ R := by
    rw [hu0, hvlast]
    exact hEnd
  have hgaps : ∀ j : Fin m, (v' j.castSucc, u' j.succ) =
      (v (j₀.succAbove j).castSucc, u (j₀.succAbove j).succ) := fun j ↦ by
    dsimp only [u', v']
    by_cases hj : j.1 < j₀.1
    · have hcs : j.castSucc < j₀ := hj
      have h1 : j.castSucc.1 < j₀.1 := hj
      have h2 : j.succ.1 ≤ j₀.1 := Nat.succ_le_of_lt hj
      have hv_eq : v' j.castSucc = v (j₀.succAbove j).castSucc := by
        rw [Fin.succAbove_of_castSucc_lt j₀ j hcs]
        dsimp only [v']
        exact ite_eq_left_iff.mpr fun h ↦ (h h1).elim
      have hu_eq : u' j.succ = u (j₀.succAbove j).succ := by
        rw [Fin.succAbove_of_castSucc_lt j₀ j hcs]
        dsimp only [u']
        exact ite_eq_left_iff.mpr fun h ↦ (h h2).elim
      exact Prod.ext hv_eq hu_eq
    · have hle : j₀ ≤ j.castSucc := Fin.mk_le_mk.mpr (Nat.le_of_not_lt hj)
      have h1 : ¬ j.castSucc.1 < j₀.1 := hj
      have h2 : ¬ j.succ.1 ≤ j₀.1 := by simp; omega
      have hv_eq : v' j.castSucc = v (j₀.succAbove j).castSucc := by
        rw [Fin.succAbove_of_le_castSucc j₀ j hle]
        dsimp only [v']
        exact ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
      have hu_eq : u' j.succ = u (j₀.succAbove j).succ := by
        rw [Fin.succAbove_of_le_castSucc j₀ j hle]
        dsimp only [u']
        exact ite_eq_right_iff.mpr fun h ↦ (h2 h).elim
      exact Prod.ext hv_eq hu_eq
  refine ⟨u', v', hR', hEnd', ?_, hgaps⟩
  dsimp only [chainExcess]
  have hend_eq : d ⟨(u' 0, v' (Fin.last m)), hEnd'⟩ = d ⟨(u 0, v (Fin.last (m + 1))), hEnd⟩ := by
    congr 1
    exact Subtype.ext (Prod.ext hu0 hvlast)
  rw [hend_eq]
  have hgap_sum : (∑ j : Fin (m + 1), max (dHat (v j.castSucc, u j.succ)) 0) =
      max (dHat (v j₀.castSucc, u j₀.succ)) 0 +
        ∑ j : Fin m, max (dHat (v' j.castSucc, u' j.succ)) 0 := by
    let gapFn : Fin (m + 1) → ℝ := fun j ↦ max (dHat (v j.castSucc, u j.succ)) 0
    have hsub : (∑ j : Fin (m + 1), gapFn j) = gapFn j₀ + ∑ j : Fin m, gapFn (j₀.succAbove j) :=
      Fin.sum_univ_succAbove gapFn j₀
    change (∑ j : Fin (m + 1), gapFn j) = _
    rw [hsub]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [gapFn]
    rw [hgaps j]
  have hmid : max (dHat (v j₀.castSucc, u j₀.succ)) 0 = d ⟨(v j₀.castSucc, u j₀.succ), hj₀⟩ := by
    rw [hdHat _ _ hj₀, max_eq_left (hd.dist_nonneg hj₀)]
  have htri :
      d ⟨(u j₀.castSucc, v j₀.succ), hRe.trans (hR j₀.castSucc) (hRe.trans hj₀ (hR j₀.succ))⟩ ≤
        d ⟨(u j₀.castSucc, v j₀.castSucc), hR j₀.castSucc⟩ +
        d ⟨(v j₀.castSucc, u j₀.succ), hj₀⟩ +
        d ⟨(u j₀.succ, v j₀.succ), hR j₀.succ⟩ := by
    have h1 := hd.dist_triangle (hR j₀.castSucc) hj₀
    have h2 := hd.dist_triangle (hRe.trans (hR j₀.castSucc) hj₀) (hR j₀.succ)
    linarith
  have hpair_sum : (∑ i : Fin (m + 1), d ⟨(u' i, v' i), hR' i⟩) ≤
      (∑ i : Fin (m + 2), d ⟨(u i, v i), hR i⟩) + d ⟨(v j₀.castSucc, u j₀.succ), hj₀⟩ := by
    let f : Fin (m + 2) → ℝ := fun i ↦ d ⟨(u i, v i), hR i⟩
    let val : ℝ := d ⟨(u j₀.castSucc, v j₀.succ),
      hRe.trans (hR j₀.castSucc) (hRe.trans hj₀ (hR j₀.succ))⟩
    have hrewrite : (∑ i : Fin (m + 1), d ⟨(u' i, v' i), hR' i⟩) =
        ∑ i : Fin (m + 1),
          if i.1 < j₀.1 then f i.castSucc else if i = j₀ then val else f i.succ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy i.1 j₀.1 with hlt | heq | hgt
      · have hle : i.1 ≤ j₀.1 := hlt.le
        simp only [hlt, ↓reduceIte]
        congr 1
        refine Subtype.ext (Prod.ext ?_ ?_)
        · dsimp only [u']; exact ite_eq_left_iff.mpr fun h ↦ (h hle).elim
        · dsimp only [v']; exact ite_eq_left_iff.mpr fun h ↦ (h hlt).elim
      · have hij : i = j₀ := Fin.ext heq
        subst hij
        simp only [lt_irrefl, ↓reduceIte]
        congr 1
        exact Subtype.ext (Prod.ext (by simp [u']) (by simp [v']))
      · have hnlt : ¬ i.1 < j₀.1 := hgt.asymm
        have hnle : ¬ i.1 ≤ j₀.1 := hgt.not_ge
        have hne : i ≠ j₀ := Fin.ne_of_gt hgt
        simp only [hnlt, ↓reduceIte, hne]
        congr 1
        refine Subtype.ext (Prod.ext ?_ ?_)
        · dsimp only [u']; exact ite_eq_right_iff.mpr fun h ↦ (hnle h).elim
        · dsimp only [v']; exact ite_eq_right_iff.mpr fun h ↦ (hnlt h).elim
    rw [hrewrite]
    have hmerge := sum_fin_succ_merge f j₀ val
    change (∑ i : Fin (m + 1),
      if i.1 < j₀.1 then f i.castSucc else if i = j₀ then val else f i.succ) ≤
      (∑ i : Fin (m + 2), f i) + d ⟨(v j₀.castSucc, u j₀.succ), hj₀⟩
    linarith
  linarith

/-- For each threshold `η > 0`, there exists a strictly positive sequence `c : ℕ → ℝ` such that
no finite chain with `η ≤ chainExcess` has all its quotient gaps dominated by a permutation of
`c ∘ (· + 1)`. -/
theorem exists_dominating_seq_for_eta {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] {R : Set (X × X)} (hRc : IsClosed R)
    (hRe : Equivalence (fun x y ↦ (x, y) ∈ R)) {d : R → ℝ}
    (hd : IsContinuousFiberwiseMetric hRe d) (dHat : C(X × X, ℝ))
    (hdHat : ∀ (x y : X) (hxy : (x, y) ∈ R), dHat (x, y) = d ⟨(x, y), hxy⟩)
    (r₀ : TopologicalSpace.CompatibleMetric (Quotient (setoidOfRel R hRe)))
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      ∀ (k : ℕ) (u v : Fin (k + 1) → X) (hR : ∀ i : Fin (k + 1), (u i, v i) ∈ R)
        (hEnd : (u 0, v (Fin.last k)) ∈ R),
        η ≤ chainExcess d dHat hR hEnd →
        ¬ ∃ σ : Fin k ≃ Fin k, ∀ j : Fin k, chainGap r₀ u v (σ j) ≤ c (j.1 + 1) := by
  have _ : T2Space X := inferInstance
  have _ : TopologicalSpace.MetrizableSpace (Quotient (setoidOfRel R hRe)) :=
    TopologicalSpace.CompatibleMetric.metrizableSpace_quotient_of_isClosed (setoidOfRel R hRe) hRc
  let P : ℕ → (ℕ → ℝ) → Prop := fun k c ↦
    ∀ (m : ℕ), m ≤ k →
      ∀ (u v : Fin (m + 1) → X) (hR : ∀ i : Fin (m + 1), (u i, v i) ∈ R)
        (hEnd : (u 0, v (Fin.last m)) ∈ R),
        η ≤ chainExcess d dHat hR hEnd →
        ¬ ∃ σ : Fin m ≃ Fin m, ∀ j : Fin m, chainGap r₀ u v (σ j) ≤ c (j.1 + 1)
  have hstep : ∀ (k : ℕ) (c : ℕ → ℝ), Antitone c → (∀ n, 0 < c n) → P k c →
      ∃ c_next : ℝ, 0 < c_next ∧ c_next ≤ c k ∧
        P (k + 1) (Function.update c (k + 1) c_next) := by
    intro k c hc_anti hc_pos hPk
    by_contra! hno
    have hbad : ∀ n : ℕ, ∃ (u v : Fin (k + 2) → X)
        (hR : ∀ i : Fin (k + 2), (u i, v i) ∈ R) (hEnd : (u 0, v (Fin.last (k + 1))) ∈ R)
        (σ : Fin (k + 1) ≃ Fin (k + 1)),
        η ≤ chainExcess d dHat hR hEnd ∧
        (∀ j : Fin (k + 1), chainGap r₀ u v (σ j) ≤
          Function.update c (k + 1) (min (c k) (1 / (n + 1 : ℝ))) (j.1 + 1)) := by
      intro n
      have hpos_n : 0 < min (c k) (1 / (n + 1 : ℝ)) := lt_min (hc_pos k) (by positivity)
      have hle_n : min (c k) (1 / (n + 1 : ℝ)) ≤ c k := min_le_left _ _
      have hnotP := hno (min (c k) (1 / (n + 1 : ℝ))) hpos_n hle_n
      dsimp only [P] at hnotP
      push Not at hnotP
      obtain ⟨m, hmle, u, v, hR, hEnd, hex, σ, hσ⟩ := hnotP
      rcases lt_or_eq_of_le hmle with hmlt | rfl
      · have hmk : m ≤ k := Nat.lt_succ_iff.mp hmlt
        refine (hPk m hmk u v hR hEnd hex ⟨σ, fun j ↦ ?_⟩).elim
        have hjne : j.1 + 1 ≠ k + 1 := by omega
        exact (hσ j).trans_eq (Function.update_of_ne hjne _ c)
      · exact ⟨u, v, hR, hEnd, σ, hex, hσ⟩
    choose un vn hRn hEndn σn hexn hσn using hbad
    obtain ⟨σ, hσ_inf⟩ := Finite.exists_infinite_fiber σn
    have hσ_freq : ∃ᶠ n in atTop, σn n = σ :=
      Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hσ_inf)
    have hσ_unb : ∀ N : ℕ, ∃ n ≥ N, σn n = σ := frequently_atTop.mp hσ_freq
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hσ_unb 0))
      fun _ prev ↦ Classical.choose (hσ_unb (prev + 1))
    have hψ_lt : ∀ m : ℕ, ψ m < ψ (m + 1) := fun m ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hσ_unb (ψ m + 1))).1
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_lt
    have hψ_mem : ∀ m : ℕ, σn (ψ m) = σ := fun m ↦ by
      cases m with
      | zero => exact (Classical.choose_spec (hσ_unb 0)).2
      | succ m => exact (Classical.choose_spec (hσ_unb (ψ m + 1))).2
    let seq : ℕ → (Fin (k + 2) → X) × (Fin (k + 2) → X) := fun m ↦ (un (ψ m), vn (ψ m))
    have hcompact : IsCompact (univ : Set ((Fin (k + 2) → X) × (Fin (k + 2) → X))) :=
      isCompact_univ
    obtain ⟨⟨u, v⟩, -, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
      hcompact.tendsto_subseq (fun m ↦ mem_univ (seq m))
    let φ : ℕ → ℕ := ψ ∘ φ₀
    have hφ_mono : StrictMono φ := hψ_mono.comp hφ₀_mono
    have hφ_lim : Tendsto (fun m ↦ (un (φ m), vn (φ m))) atTop (𝓝 (u, v)) := hφ₀_lim
    have hφ_sigma : ∀ m : ℕ, σn (φ m) = σ := fun m ↦ hψ_mem (φ₀ m)
    have hu_lim : ∀ i : Fin (k + 2), Tendsto (fun m ↦ un (φ m) i) atTop (𝓝 (u i)) :=
      fun i ↦ (continuous_apply i).continuousAt.tendsto.comp
        (continuous_fst.continuousAt.tendsto.comp hφ_lim)
    have hv_lim : ∀ i : Fin (k + 2), Tendsto (fun m ↦ vn (φ m) i) atTop (𝓝 (v i)) :=
      fun i ↦ (continuous_apply i).continuousAt.tendsto.comp
        (continuous_snd.continuousAt.tendsto.comp hφ_lim)
    have hR : ∀ i : Fin (k + 2), (u i, v i) ∈ R := fun i ↦
      hRc.mem_of_tendsto ((hu_lim i).prodMk_nhds (hv_lim i))
        (Eventually.of_forall fun m ↦ hRn (φ m) i)
    have hEnd : (u 0, v (Fin.last (k + 1))) ∈ R :=
      hRc.mem_of_tendsto ((hu_lim 0).prodMk_nhds (hv_lim (Fin.last (k + 1))))
        (Eventually.of_forall fun m ↦ hEndn (φ m))
    have hd_lim : ∀ (a b : ℕ → X) (a₀ b₀ : X) (hab : ∀ m, (a m, b m) ∈ R)
        (hab₀ : (a₀, b₀) ∈ R), Tendsto a atTop (𝓝 a₀) → Tendsto b atTop (𝓝 b₀) →
        Tendsto (fun m ↦ d ⟨(a m, b m), hab m⟩) atTop (𝓝 (d ⟨(a₀, b₀), hab₀⟩)) := by
      intro a b a₀ b₀ hab hab₀ ha hb
      have hsub : Tendsto (fun m ↦ (⟨(a m, b m), hab m⟩ : R)) atTop
          (𝓝 ⟨(a₀, b₀), hab₀⟩) :=
        tendsto_subtype_rng.mpr (ha.prodMk_nhds hb)
      exact hd.continuous.continuousAt.tendsto.comp hsub
    have hdHat_lim : ∀ (a b : ℕ → X) (a₀ b₀ : X), Tendsto a atTop (𝓝 a₀) →
        Tendsto b atTop (𝓝 b₀) →
        Tendsto (fun m ↦ max (dHat (a m, b m)) 0) atTop (𝓝 (max (dHat (a₀, b₀)) 0)) := by
      intro a b a₀ b₀ ha hb
      exact (continuous_id.max continuous_const).continuousAt.tendsto.comp
        (dHat.continuous.continuousAt.tendsto.comp (ha.prodMk_nhds hb))
    have hex_lim : Tendsto (fun m ↦ chainExcess d dHat (hRn (φ m)) (hEndn (φ m))) atTop
        (𝓝 (chainExcess d dHat hR hEnd)) := by
      refine ((hd_lim _ _ _ _ _ hEnd (hu_lim 0) (hv_lim (Fin.last (k + 1)))).sub
        (tendsto_fin_sum fun i ↦
          hd_lim _ _ _ _ _ (hR i) (hu_lim i) (hv_lim i))).sub
        (tendsto_fin_sum fun j ↦
          hdHat_lim _ _ _ _ (hv_lim j.castSucc) (hu_lim j.succ))
    have hex : η ≤ chainExcess d dHat hR hEnd :=
      ge_of_tendsto hex_lim (Eventually.of_forall fun m ↦ hexn (φ m))
    let mr₀ : MetricSpace (Quotient (setoidOfRel R hRe)) := r₀.toMetricSpace
    have hr₀_cont : Continuous
        (fun p : Quotient (setoidOfRel R hRe) × Quotient (setoidOfRel R hRe) ↦ r₀ p.1 p.2) :=
      @continuous_dist _ mr₀.toPseudoMetricSpace
    have hgap_lim : ∀ j : Fin (k + 1),
        Tendsto (fun m ↦ chainGap r₀ (un (φ m)) (vn (φ m)) j) atTop
          (𝓝 (chainGap r₀ u v j)) := fun j ↦
      hr₀_cont.continuousAt.tendsto.comp
        ((continuous_quotient_mk'.continuousAt.tendsto.comp (hv_lim j.castSucc)).prodMk_nhds
          (continuous_quotient_mk'.continuousAt.tendsto.comp (hu_lim j.succ)))
    have hgap_le : ∀ j : Fin k, chainGap r₀ u v (σ j.castSucc) ≤ c (j.1 + 1) := by
      intro j
      refine le_of_tendsto (hgap_lim (σ j.castSucc)) (Eventually.of_forall fun m ↦ ?_)
      have hjne : j.castSucc.1 + 1 ≠ k + 1 := by simp; omega
      have h := hσn (φ m) j.castSucc
      rw [hφ_sigma m] at h
      exact h.trans_eq (Function.update_of_ne hjne _ c)
    have hgap_last0 : chainGap r₀ u v (σ (Fin.last k)) = 0 := by
      have htend_inv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hle0 : chainGap r₀ u v (σ (Fin.last k)) ≤ 0 := by
        refine le_of_tendsto_of_tendsto (hgap_lim (σ (Fin.last k))) htend_inv
          (Eventually.of_forall fun m ↦ ?_)
        have h := hσn (φ m) (Fin.last k)
        rw [hφ_sigma m] at h
        have hlast : (Fin.last k).1 + 1 = k + 1 := by simp
        rw [hlast, Function.update_self] at h
        have hmle : (m + 1 : ℝ) ≤ (φ m + 1 : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (hφ_mono.id_le m)
        have hdiv : (1 : ℝ) / (φ m + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hmle
        exact h.trans (min_le_right _ _ |>.trans hdiv)
      exact le_antisymm hle0 (r₀.dist_nonneg _ _)
    let j₀ : Fin (k + 1) := σ (Fin.last k)
    have hj₀ : (v j₀.castSucc, u j₀.succ) ∈ R :=
      Quotient.exact (r₀.eq_of_dist_eq_zero hgap_last0)
    obtain ⟨u', v', hR', hEnd', hex', hgaps⟩ :=
      merge_chain_step d hd dHat hdHat hR hEnd j₀ hj₀
    have hex'_eta : η ≤ chainExcess d dHat hR' hEnd' := hex.trans hex'
    have hdom : ∃ τ : Fin k ≃ Fin k,
        ∀ j : Fin k, chainGap r₀ u' v' (τ j) ≤ c (j.1 + 1) := by
      have hgap_eq : ∀ j : Fin k,
          chainGap r₀ u' v' j = chainGap r₀ u v (j₀.succAbove j) := fun j ↦ by
        simp only [chainGap]
        have hv_eq : v' j.castSucc = v (j₀.succAbove j).castSucc := congrArg Prod.fst (hgaps j)
        have hu_eq : u' j.succ = u (j₀.succAbove j).succ := congrArg Prod.snd (hgaps j)
        rw [hv_eq, hu_eq]
      obtain ⟨τ, hτ⟩ := dominatedBy_comp_emb hc_anti ⟨σ, fun j ↦ by
        rcases eq_or_lt_of_le (Fin.is_le j) with hj | hj
        · have hjlast : j = Fin.last k := Fin.ext hj
          rw [hjlast]
          change chainGap r₀ u v j₀ ≤ c (k + 1)
          rw [hgap_last0]
          exact (hc_pos (k + 1)).le
        · have hjcast : j = (⟨j.1, hj⟩ : Fin k).castSucc := by ext; rfl
          rw [hjcast]
          exact hgap_le ⟨j.1, hj⟩⟩ ⟨j₀.succAbove, Fin.succAbove_right_injective⟩
      exact ⟨τ, fun j ↦ (hgap_eq (τ j)).symm ▸ hτ j⟩
    exact hPk k le_rfl u' v' hR' hEnd' hex'_eta hdom
  have hbase : ∃ c₀ : ℕ → ℝ, Antitone c₀ ∧ (∀ n, 0 < c₀ n) ∧ P 0 c₀ := by
    refine ⟨fun n ↦ 1 / (n + 1 : ℝ), fun a b hab ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab),
      fun n ↦ by positivity, fun m hm u v hR hEnd hex _ ↦ ?_⟩
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    rw [chainExcess_zero] at hex
    linarith
  obtain ⟨c₀, hc₀_anti, hc₀_pos, hP0⟩ := hbase
  let State := { f : ℕ → ℝ // Antitone f ∧ ∀ n, 0 < f n }
  have hex_next : ∀ k : ℕ, ∀ s : State, P k s.1 →
      ∃ s' : State, P (k + 1) s'.1 ∧ (∀ n ≤ k, s'.1 n = s.1 n) := by
    intro k ⟨f, hf_anti, hf_pos⟩ hPk
    obtain ⟨cn, hcn_pos, hcn_le, hPk1⟩ := hstep k f hf_anti hf_pos hPk
    let f' : ℕ → ℝ := fun n ↦ if n ≤ k then f n else cn
    have hf'_anti : Antitone f' := fun a b hab ↦ by
      dsimp only [f']
      by_cases ha : a ≤ k <;> by_cases hb : b ≤ k
      · simp only [ha, ↓reduceIte, hb]
        exact hf_anti hab
      · simp only [ha, ↓reduceIte, hb]
        exact hcn_le.trans (hf_anti ha)
      · omega
      · simp only [ha, ↓reduceIte, hb, le_rfl]
    have hf'_pos : ∀ n, 0 < f' n := fun n ↦ by
      dsimp only [f']
      by_cases hn : n ≤ k
      · simp only [hn, ↓reduceIte]
        exact hf_pos n
      · simp only [hn, ↓reduceIte]
        exact hcn_pos
    have hPf' : P (k + 1) f' := by
      intro m hm u v hR hEnd hex ⟨σ, hσ⟩
      refine hPk1 m hm u v hR hEnd hex ⟨σ, fun j ↦ ?_⟩
      have hle : j.1 + 1 ≤ k + 1 := by omega
      have heq : Function.update f (k + 1) cn (j.1 + 1) = f' (j.1 + 1) := by
        dsimp only [f']
        rcases eq_or_lt_of_le hle with hj | hj
        · have hnle : ¬ k + 1 ≤ k := by omega
          rw [hj, Function.update_self]
          exact (ite_eq_right_iff.mpr fun h ↦ (hnle h).elim).symm
        · have hjle : j.1 + 1 ≤ k := Nat.lt_succ_iff.mp hj
          have hjne : j.1 + 1 ≠ k + 1 := by omega
          rw [Function.update_of_ne hjne]
          exact (ite_eq_left_iff.mpr fun h ↦ (h hjle).elim).symm
      exact (hσ j).trans_eq heq.symm
    exact ⟨⟨f', hf'_anti, hf'_pos⟩, hPf', fun n hn ↦ by simp [f', hn]⟩
  let SeqState := { p : ℕ × State // P p.1 p.2.1 }
  let stepSeq : SeqState → SeqState := fun q ↦
    ⟨⟨q.1.1 + 1, Classical.choose (hex_next q.1.1 q.1.2 q.2)⟩,
      (Classical.choose_spec (hex_next q.1.1 q.1.2 q.2)).1⟩
  let seq : ℕ → SeqState :=
    Nat.rec ⟨⟨0, ⟨c₀, hc₀_anti, hc₀_pos⟩⟩, hP0⟩ (fun _ q ↦ stepSeq q)
  have hseq_fst : ∀ k : ℕ, (seq k).1.1 = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (stepSeq (seq k)).1.1 = k + 1
      simp [stepSeq, ih]
  have hseq_agree_succ : ∀ k n : ℕ, n ≤ k → (seq (k + 1)).1.2.1 n = (seq k).1.2.1 n := by
    intro k n hn
    change (stepSeq (seq k)).1.2.1 n = (seq k).1.2.1 n
    have hspec := (Classical.choose_spec (hex_next (seq k).1.1 (seq k).1.2 (seq k).2)).2 n
    have hn' : n ≤ (seq k).1.1 := (hseq_fst k).symm ▸ hn
    exact hspec hn'
  have hseq_agree : ∀ k m n : ℕ, k ≤ m → n ≤ k → (seq m).1.2.1 n = (seq k).1.2.1 n := by
    intro k m n hkm hnk
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
      subst hk0
      rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rfl
      · have hm : k ≤ m := Nat.lt_succ_iff.mp hlt
        exact (hseq_agree_succ m n (hnk.trans hm)).trans (ih hm)
  let c : ℕ → ℝ := fun n ↦ (seq n).1.2.1 n
  refine ⟨c, fun n ↦ (seq n).1.2.2.2 n, fun k u v hR hEnd hex ⟨σ, hσ⟩ ↦ ?_⟩
  have hPk : P k (seq k).1.2.1 := by
    have hP := (seq k).2
    rwa [hseq_fst k] at hP
  refine hPk k le_rfl u v hR hEnd hex ⟨σ, fun j ↦ ?_⟩
  have hjle : j.1 + 1 ≤ k := j.isLt
  have heq : (seq k).1.2.1 (j.1 + 1) = c (j.1 + 1) :=
    hseq_agree (j.1 + 1) k (j.1 + 1) hjle le_rfl
  rw [heq]
  exact hσ j

end ChainReduction

end Papers.arxiv_2610_00344
