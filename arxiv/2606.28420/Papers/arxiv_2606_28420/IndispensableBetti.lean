module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. García-Marco, R. Tapia-Ramos, A.
   Vigneron-Tenorio, "A note on strong affine semigroups", arXiv:2606.28420,
   https://arxiv.org/abs/2606.28420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CohenMacaulay.SemigroupRing
public import PaperLib.RingTheory.MvPolynomial.ToricBetti
public import Papers.arxiv_2606_28420.Characterizations
public import Papers.arxiv_2606_28420.SpecialStrong

/-!
# Indispensable Monomials and Betti Elements of Strong Semigroups

This module formalizes Section 7 (`\label{sec:indisp}`, lines 526–661) of *A note on strong affine
semigroups* (`arXiv:2606.28420`), studying the toric (semigroup) ideal $I_S$, indispensable
monomials, and Betti elements of strong, special strong, simplicial strong, and Cohen–Macaulay
simplicial strong affine semigroups.

## Main declarations

- `GenIdx`, `genVec`, `coordSumHom`: $S$-graded variable indexing by $E \sqcup A$ and positive
  grading on `Fin p → ℕ`.
- `mem_bettiDegrees_semigroupIdeal_iff`: Eliahou's connectivity characterization of Betti degrees
  for $I_S$ (Theorem `\ref{TheoremShalom}`).
- `fiber_ncard_eq_one_of_mem_apSet`, `not_isBettiDegree_of_mem_apSet`: elements of
  $\mathrm{Ap}(S, E)$ have singleton fibers (one-vertex fiber complexes) and are never Betti
  degrees (Lemma at lines 547–549).
- `minPosetBasis`, `tSet`, `tPrimeSet`, `isIndispensableMonomial_y_iff`: Hilbert basis of a
  subset of $\mathbb{N}^\iota$, the sets $T_j$ and $T'_j$, and complete classification of
  indispensable monomials involving at least one $y$-variable (Theorem `\ref{TheoremYiYj}`).
- `isIndispensableMonomial_y_of_specialStrong_iff`: refinement for special strong affine
  semigroups (Corollary `\ref{CorollaryYiYj}`).
- `IsSimplicialStrongWithCardMult`, `indispensable_degrees_simplicial`: $S$-degrees of all
  indispensable monomials when $S$ is simplicial strong with $|\mathrm{Mult}(S)| = p$
  (Lemma `\ref{IndispSimplicial}`).
- `bettiDegrees_of_cohenMacaulay_simplicial_strong`: complete classification of Betti degrees for
  Cohen–Macaulay simplicial strong semigroups with $|\mathrm{Mult}(S)| = p$
  (Proposition `\ref{CM_simplicial_strong}`).

## Source correspondence

- `Strong_arXiv.tex`, Section 7, lines 526–661.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2606_28420

open Algebra Function

/-! ### Semigroup Ideal Setup and Eliahou's Characterization -/

section SemigroupIdealSetup

/-- Variable index type `↥(mult S hS) ⊕ ↥(extraGens S hS)` for the $S$-graded polynomial ring
`MvPolynomial (GenIdx S hS) k`, indexing `Mult(S)` on the left and `A = msg(S) \ Mult(S)` on the
right. -/
abbrev GenIdx {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) : Type :=
  ↥(mult S hS) ⊕ ↥(extraGens S hS)

/-- Generator map sending each variable index in `GenIdx S hS` to its vector in `msgSet S`. -/
noncomputable def genVec {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    GenIdx S hS → (Fin p → ℕ) :=
  Sum.elim Subtype.val Subtype.val

/-- Definitional unfolding of `genVec`. -/
theorem genVec_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    genVec S hS = Sum.elim Subtype.val Subtype.val := by
  rw [genVec]

@[simp]
lemma genVec_inl {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) (e : ↥(mult S hS)) :
    genVec S hS (.inl e) = e.1 := by
  rw [genVec_def, Sum.elim_inl]

@[simp]
lemma genVec_inr {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) (a : ↥(extraGens S hS)) :
    genVec S hS (.inr a) = a.1 := by
  rw [genVec_def, Sum.elim_inr]

/-- Additive coordinate-sum grading `(Fin p → ℕ) →+ ℕ`. -/
def coordSumHom (p : ℕ) : (Fin p → ℕ) →+ ℕ where
  toFun := coordSum
  map_zero' := coordSum_zero p
  map_add' := coordSum_add

/-- Definitional unfolding of `coordSumHom`. -/
theorem coordSumHom_def (p : ℕ) :
    coordSumHom p =
      { toFun := coordSum, map_zero' := coordSum_zero p, map_add' := coordSum_add } := by
  rw [coordSumHom]

@[simp]
lemma coordSumHom_apply (p : ℕ) (x : Fin p → ℕ) : coordSumHom p x = coordSum x := by
  rw [coordSumHom_def]
  rfl

theorem genVec_mem_msgSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (i : GenIdx S hS) : genVec S hS i ∈ msgSet S := by
  rcases i with e | a
  · rw [genVec_inl]
    exact multSet_subset_msgSet S ((mem_mult_iff hS).mp e.2)
  · rw [genVec_inr]
    exact (mem_extraGensSet_iff.mp ((mem_extraGens_iff hS).mp a.2)).1

/-- The range of `genVec S hS` is the minimal generating set `msgSet S`. -/
theorem range_genVec_eq_msgSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    Set.range (genVec S hS) = msgSet S := by
  ext x
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ genVec_mem_msgSet i, fun hx ↦ ?_⟩
  by_cases hm : x ∈ multSet S
  · exact ⟨.inl ⟨x, (mem_mult_iff hS).mpr hm⟩, genVec_inl S hS _⟩
  · exact ⟨.inr ⟨x, (mem_extraGens_iff hS).mpr (mem_extraGensSet_iff.mpr ⟨hx, hm⟩)⟩,
      genVec_inr S hS _⟩

/-- `genVec S hS` is injective since `mult S hS` and `extraGens S hS` are disjoint. -/
theorem genVec_injective {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    Injective (genVec S hS) := by
  intro i₁ i₂ h
  rcases i₁ with e₁ | a₁ <;> rcases i₂ with e₂ | a₂
  · rw [genVec_inl, genVec_inl] at h; exact congrArg Sum.inl (Subtype.ext h)
  · rw [genVec_inl, genVec_inr] at h
    exact (Finset.disjoint_left.mp (disjoint_mult_extraGens S hS) e₁.2 (h ▸ a₂.2)).elim
  · rw [genVec_inr, genVec_inl] at h
    exact (Finset.disjoint_left.mp (disjoint_mult_extraGens S hS) e₂.2 (h.symm ▸ a₁.2)).elim
  · rw [genVec_inr, genVec_inr] at h; exact congrArg Sum.inr (Subtype.ext h)

/-- Every generator vector `genVec S hS i` has strictly positive coordinate sum. -/
theorem coordSumHom_genVec_pos {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (i : GenIdx S hS) : 0 < coordSumHom p (genVec S hS i) := by
  rw [coordSumHom_apply, coordSum_pos_iff]
  exact (mem_msgSet_iff.mp (genVec_mem_msgSet i)).2.1

private lemma linearCombination_genVec_mem {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (u : GenIdx S hS →₀ ℕ) : Finsupp.linearCombination ℕ (genVec S hS) u ∈ S := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact S.sum_mem fun i _ ↦ S.nsmul_mem (msgSet_subset S (genVec_mem_msgSet i)) (u i)

private lemma exists_mem_fiber_of_mem {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {s : Fin p → ℕ} (hs : s ∈ S) :
    ∃ u : GenIdx S hS →₀ ℕ, u ∈ ToricIdeal.fiber (genVec S hS) s := by
  have hs_cl : s ∈ AddSubmonoid.closure (msgSet S) := by rwa [closure_msgSet_eq hS]
  clear hs
  induction hs_cl using AddSubmonoid.closure_induction with
  | mem y hy =>
    rw [← range_genVec_eq_msgSet S hS] at hy
    obtain ⟨i, rfl⟩ := hy
    exact ⟨Finsupp.single i 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ iha ihb =>
    obtain ⟨u, hu⟩ := iha; obtain ⟨v, hv⟩ := ihb
    exact ⟨u + v, ToricIdeal.fiber_add_mem hu hv⟩

private lemma fiber_genVec_finite {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (m : Fin p → ℕ) : (ToricIdeal.fiber (genVec S hS) m).Finite :=
  ToricIdeal.finite_fiber (coordSumHom p) (coordSumHom_genVec_pos S hS) m

private lemma linearCombination_genVec_eq_sum {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {hS : S.FG} (u : GenIdx S hS →₀ ℕ) :
    Finsupp.linearCombination ℕ (genVec S hS) u =
      (∑ e : ↥(mult S hS), u (.inl e) • e.1) +
        ∑ a : ↥(extraGens S hS), u (.inr a) • a.1 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    Fintype.sum_sum_type]
  simp only [genVec_inl, genVec_inr]

private lemma fiber_msg_eq_singleton {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (g : GenIdx S hS) : ToricIdeal.fiber (genVec S hS) (genVec S hS g) = {Finsupp.single g 1} := by
  ext u
  rw [ToricIdeal.mem_fiber_iff, Set.mem_singleton_iff]
  constructor
  · intro hu
    have hu0 : u ≠ 0 := fun h0 ↦ by
      have hpos := coordSumHom_genVec_pos S hS g
      rw [← hu, h0, map_zero, map_zero] at hpos; omega
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hu0
    have hi_le : 1 ≤ u i := Nat.pos_of_ne_zero hi
    have hu_split : u = Finsupp.single i 1 + (u - Finsupp.single i 1) := by
      ext j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    have hsum : genVec S hS i +
        Finsupp.linearCombination ℕ (genVec S hS) (u - Finsupp.single i 1) = genVec S hS g := by
      rw [← one_smul ℕ (genVec S hS i), ← Finsupp.linearCombination_single, ← map_add,
        ← hu_split, hu]
    have hg_msg := mem_msgSet_iff.mp (genVec_mem_msgSet g)
    have hi_msg := mem_msgSet_iff.mp (genVec_mem_msgSet i)
    have hig := hg_msg.2.2 (genVec S hS i) hi_msg.1 hi_msg.2.1
      (leMonoid_iff.mpr ⟨_, linearCombination_genVec_mem _, hsum⟩)
    obtain rfl := genVec_injective S hS hig
    have hrem : Finsupp.linearCombination ℕ (genVec S hS) (u - Finsupp.single i 1) = 0 :=
      add_left_cancel (a := genVec S hS i) (by rw [hsum, add_zero])
    have hrem0 := (ToricIdeal.linearCombination_eq_zero_iff_of_pos_grading
      (coordSumHom p) (coordSumHom_genVec_pos S hS)).mp hrem
    rw [hu_split, hrem0, add_zero]
  · rintro rfl; simp

/-- Theorem `\ref{TheoremShalom}`: for any minimal binomial generating set `Λ` of the semigroup
ideal `TauCeti.toricIdeal k (genVec S hS)`, the `S`-degrees of elements of `Λ` are precisely the
Betti degrees `ToricIdeal.IsBettiDegree (genVec S hS) m`. -/
theorem mem_bettiDegrees_semigroupIdeal_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {k : Type*} [Field k] {Λ : Set (MvPolynomial (GenIdx S hS) k)}
    (hΛ : ToricIdeal.IsMinimalBinomialGenSet k (genVec S hS) Λ) (m : Fin p → ℕ) :
    (∃ f ∈ Λ, ∃ u ∈ f.support, Finsupp.linearCombination ℕ (genVec S hS) u = m) ↔
      ToricIdeal.IsBettiDegree (genVec S hS) m := by
  rw [ToricIdeal.isBettiDegree_iff]
  exact ToricIdeal.mem_bettiDegrees_of_isMinimalBinomialGenSet_iff
    (coordSumHom p) (coordSumHom_genVec_pos S hS) hΛ m

end SemigroupIdealSetup

/-! ### Fibers Over the Apéry Set -/

section AperyFiber

private noncomputable def genIdxEquivMsg {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    GenIdx S hS ≃ ↥(msg S hS) where
  toFun := Sum.elim
    (fun e ↦ ⟨e.1, (mem_msg_iff hS).mpr (multSet_subset_msgSet S ((mem_mult_iff hS).mp e.2))⟩)
    (fun a ↦ ⟨a.1, (mem_msg_iff hS).mpr
      (mem_extraGensSet_iff.mp ((mem_extraGens_iff hS).mp a.2)).1⟩)
  invFun g :=
    let _ := Classical.propDecidable
    if hg : g.1 ∈ mult S hS then .inl ⟨g.1, hg⟩
    else .inr ⟨g.1, (mem_extraGens_iff hS).mpr
      (mem_extraGensSet_iff.mpr ⟨(mem_msg_iff hS).mp g.2, by simpa using hg⟩)⟩
  left_inv i := by
    classical
    rcases i with e | a
    · simp [e.2]
    · have hnot : a.1 ∉ mult S hS := fun hm ↦
        Finset.disjoint_left.mp (disjoint_mult_extraGens S hS) hm a.2
      simp [hnot]
  right_inv g := by
    classical
    by_cases hg : g.1 ∈ mult S hS <;> simp [hg]

/-- Lemma (lines 547–549): for a strong affine semigroup `S` and `m ∈ Ap(S, E)`, the fiber
`ToricIdeal.fiber (genVec S hS) m` has cardinality `1` (the complex $\nabla_m$ has one vertex). -/
theorem fiber_ncard_eq_one_of_mem_apSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) {m : Fin p → ℕ} (hm : m ∈ apSet S (multSet S)) :
    (ToricIdeal.fiber (genVec S hS) m).ncard = 1 := by
  obtain ⟨u₀, hu₀⟩ := exists_mem_fiber_of_mem hS (mem_apSet_iff.mp hm).1
  have huniq := hasUniqueMsgExpr_iff.mp (unique_msgExpr_of_isStrong_of_mem_apSet hS hstrong hm)
  have hsing : ToricIdeal.fiber (genVec S hS) m = {u₀} := by
    ext u
    rw [Set.mem_singleton_iff]
    refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hu₀⟩
    have hsum (w : GenIdx S hS →₀ ℕ) (hw : w ∈ ToricIdeal.fiber (genVec S hS) m) :
        (∑ g : ↥(msg S hS), w ((genIdxEquivMsg S hS).symm g) • g.1) = m := by
      have hval (g : ↥(msg S hS)) : genVec S hS ((genIdxEquivMsg S hS).symm g) = g.1 := by
        have hinv := congrArg Subtype.val ((genIdxEquivMsg S hS).apply_symm_apply g)
        rcases h : (genIdxEquivMsg S hS).symm g with e | a <;>
          · rw [h] at hinv; simpa [genIdxEquivMsg] using hinv
      calc
        ∑ g : ↥(msg S hS), w ((genIdxEquivMsg S hS).symm g) • g.1
            = ∑ g : ↥(msg S hS), w ((genIdxEquivMsg S hS).symm g) •
                genVec S hS ((genIdxEquivMsg S hS).symm g) :=
              Finset.sum_congr rfl fun g _ ↦ by rw [hval g]
        _ = ∑ i : GenIdx S hS, w i • genVec S hS i :=
              Equiv.sum_comp (genIdxEquivMsg S hS).symm (fun i ↦ w i • genVec S hS i)
        _ = Finsupp.linearCombination ℕ (genVec S hS) w := by
              rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        _ = m := ToricIdeal.mem_fiber_iff.mp hw
    have hceq := huniq _ _ (hsum u hu) (hsum u₀ hu₀)
    ext i
    simpa using congrFun hceq (genIdxEquivMsg S hS i)
  rw [hsing, Set.ncard_singleton]

private lemma not_isBettiDegree_of_fiber_eq_singleton {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {hS : S.FG} {m : Fin p → ℕ} {u₀ : GenIdx S hS →₀ ℕ}
    (hsing : ToricIdeal.fiber (genVec S hS) m = {u₀}) :
    ¬ ToricIdeal.IsBettiDegree (genVec S hS) m := by
  intro hbetti
  have hsub : Subsingleton (ToricIdeal.fiber (genVec S hS) m) := ⟨fun x y ↦ by
    have hx : x.1 = u₀ := Set.mem_singleton_iff.mp ((Set.ext_iff.mp hsing x.1).mp x.2)
    have hy : y.1 = u₀ := Set.mem_singleton_iff.mp ((Set.ext_iff.mp hsing y.1).mp y.2)
    exact Subtype.ext (hx.trans hy.symm)⟩
  exact (ToricIdeal.isBettiDegree_iff.mp hbetti).2.2
    (@SimpleGraph.Connected.of_subsingleton _ _
      ⟨⟨u₀, by rw [hsing]; exact Set.mem_singleton u₀⟩⟩ hsub)

/-- No element `m ∈ Ap(S, E)` of a strong affine semigroup `S` is a Betti degree of `I_S`. -/
theorem not_isBettiDegree_of_mem_apSet {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) {m : Fin p → ℕ} (hm : m ∈ apSet S (multSet S)) :
    ¬ ToricIdeal.IsBettiDegree (genVec S hS) m := by
  obtain ⟨u₀, hsing⟩ := Set.ncard_eq_one.mp (fiber_ncard_eq_one_of_mem_apSet hS hstrong hm)
  exact not_isBettiDegree_of_fiber_eq_singleton hsing

end AperyFiber

/-! ### Hilbert Basis, $T_j$, $T'_j$, Theorem `\ref{TheoremYiYj}`, and Corollary
`\ref{CorollaryYiYj}` -/

section TheoremYiYj

/-- Minimal elements (`Hilb(L)`) of a set `L ⊆ ι → ℕ` under the componentwise partial order. -/
def minPosetBasis {ι : Type*} (L : Set (ι → ℕ)) : Set (ι → ℕ) :=
  {ω ∈ L | ∀ ω' ∈ L, ω' ≤ ω → ω' = ω}

/-- Definitional unfolding of `minPosetBasis`. -/
theorem minPosetBasis_def {ι : Type*} (L : Set (ι → ℕ)) :
    minPosetBasis L = {ω ∈ L | ∀ ω' ∈ L, ω' ≤ ω → ω' = ω} := by
  rw [minPosetBasis]

@[simp]
lemma mem_minPosetBasis_iff {ι : Type*} {L : Set (ι → ℕ)} {ω : ι → ℕ} :
    ω ∈ minPosetBasis L ↔ ω ∈ L ∧ ∀ ω' ∈ L, ω' ≤ ω → ω' = ω := by
  rw [minPosetBasis_def]
  exact Set.mem_sep_iff

/-- The set $T_j$ of exponent vectors $\alpha \in \mathbb{N}^t$ where
$\# C_{\sum \alpha_i e_i + a_j} \ge 2$ and $\# C_{\sum \alpha_i e_i} = 1$. -/
noncomputable def tSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (a : ↥(extraGens S hS)) : Set (↥(mult S hS) → ℕ) :=
  {α | 2 ≤ (ToricIdeal.fiber (genVec S hS) ((∑ e : ↥(mult S hS), α e • e.1) + a.1)).ncard ∧
    (ToricIdeal.fiber (genVec S hS) (∑ e : ↥(mult S hS), α e • e.1)).ncard = 1}

/-- Definitional unfolding of `tSet`. -/
theorem tSet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (a : ↥(extraGens S hS)) :
    tSet S hS a =
      {α | 2 ≤ (ToricIdeal.fiber (genVec S hS) ((∑ e : ↥(mult S hS), α e • e.1) + a.1)).ncard ∧
        (ToricIdeal.fiber (genVec S hS) (∑ e : ↥(mult S hS), α e • e.1)).ncard = 1} := by
  rw [tSet]

@[simp]
lemma mem_tSet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    {a : ↥(extraGens S hS)} {α : ↥(mult S hS) → ℕ} :
    α ∈ tSet S hS a ↔
      2 ≤ (ToricIdeal.fiber (genVec S hS) ((∑ e : ↥(mult S hS), α e • e.1) + a.1)).ncard ∧
      (ToricIdeal.fiber (genVec S hS) (∑ e : ↥(mult S hS), α e • e.1)).ncard = 1 := by
  rw [tSet_def, Set.mem_ofPred_eq]

/-- The set $T'_j$ of exponent vectors $\alpha \in \mathbb{N}^t$ where
$\# C_{\sum \alpha_i e_i + 2a_j} \ge 2$ and $\# C_{\sum \alpha_i e_i + a_j} = 1$. -/
noncomputable def tPrimeSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (a : ↥(extraGens S hS)) : Set (↥(mult S hS) → ℕ) :=
  {α | 2 ≤ (ToricIdeal.fiber (genVec S hS)
        ((∑ e : ↥(mult S hS), α e • e.1) + 2 • a.1)).ncard ∧
      (ToricIdeal.fiber (genVec S hS) ((∑ e : ↥(mult S hS), α e • e.1) + a.1)).ncard = 1}

/-- Definitional unfolding of `tPrimeSet`. -/
theorem tPrimeSet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (a : ↥(extraGens S hS)) :
    tPrimeSet S hS a =
      {α | 2 ≤ (ToricIdeal.fiber (genVec S hS)
            ((∑ e : ↥(mult S hS), α e • e.1) + 2 • a.1)).ncard ∧
          (ToricIdeal.fiber (genVec S hS) ((∑ e : ↥(mult S hS), α e • e.1) + a.1)).ncard = 1} := by
  rw [tPrimeSet]

@[simp]
lemma mem_tPrimeSet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    {a : ↥(extraGens S hS)} {α : ↥(mult S hS) → ℕ} :
    α ∈ tPrimeSet S hS a ↔
      2 ≤ (ToricIdeal.fiber (genVec S hS)
            ((∑ e : ↥(mult S hS), α e • e.1) + 2 • a.1)).ncard ∧
          (ToricIdeal.fiber (genVec S hS) ((∑ e : ↥(mult S hS), α e • e.1) + a.1)).ncard = 1 := by
  rw [tPrimeSet_def, Set.mem_ofPred_eq]

private lemma disjoint_support_iff {α : Type*} (u v : α →₀ ℕ) :
    Disjoint u.support v.support ↔ ∀ i, 1 ≤ u i → v i = 0 := by
  rw [Finset.disjoint_left]
  simp only [Finsupp.mem_support_iff, ne_eq]
  exact ⟨fun h i hi ↦ by by_contra hv; exact h (by omega) hv,
    fun h i hu hv ↦ hv (h i (Nat.pos_of_ne_zero hu))⟩

private lemma finsupp_sub_single_add {α : Type*} (v : α →₀ ℕ) (i : α) (c : ℕ) (hc : c ≤ v i) :
    (v - Finsupp.single i c) + Finsupp.single i c = v := by
  classical
  ext j; by_cases hj : j = i
  · subst hj; simp; omega
  · simp [hj]

private lemma finsupp_sub_two_singles_add {α : Type*} (v : α →₀ ℕ) {i₁ i₂ : α} (hne : i₁ ≠ i₂)
    (h1 : 1 ≤ v i₁) (h2 : 1 ≤ v i₂) :
    (Finsupp.single i₁ 1 + Finsupp.single i₂ 1) +
        (v - Finsupp.single i₁ 1 - Finsupp.single i₂ 1) = v := by
  classical
  ext j; by_cases hj1 : j = i₁ <;> by_cases hj2 : j = i₂
  · exact (hne (hj1.symm.trans hj2)).elim
  · subst hj1; simp [hne]; omega
  · subst hj2; simp [hne.symm]; omega
  · simp [hj1, hj2]

private lemma sum_inl_single_inl {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (ω : ↥(mult S hS) → ℕ) (e₀ : ↥(mult S hS)) :
    (∑ e : ↥(mult S hS), Finsupp.single (.inl e : GenIdx S hS) (ω e)) (.inl e₀) = ω e₀ := by
  simp [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]

private lemma sum_inl_single_inr {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (ω : ↥(mult S hS) → ℕ) (a : ↥(extraGens S hS)) :
    (∑ e : ↥(mult S hS), Finsupp.single (.inl e : GenIdx S hS) (ω e)) (.inr a) = 0 := by
  simp [Finsupp.coe_finsetSum, Finset.sum_apply]

private lemma linearCombination_sum_inl {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (ω : ↥(mult S hS) → ℕ) :
    Finsupp.linearCombination ℕ (genVec S hS)
        (∑ e : ↥(mult S hS), Finsupp.single (.inl e : GenIdx S hS) (ω e)) =
      ∑ e : ↥(mult S hS), ω e • e.1 := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [Finsupp.linearCombination_single, genVec_inl]

private lemma finsupp_eq_sum_inl_add_single_inr {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {hS : S.FG} {u : GenIdx S hS →₀ ℕ} {a : ↥(extraGens S hS)}
    (ha_only : ∀ a' : ↥(extraGens S hS), a' ≠ a → u (.inr a') = 0) :
    u = (∑ e : ↥(mult S hS), Finsupp.single (.inl e) (u (.inl e))) +
      Finsupp.single (.inr a) (u (.inr a)) := by
  ext i; rcases i with e | a'
  · rw [Finsupp.coe_add, Pi.add_apply, sum_inl_single_inl]; simp
  · rw [Finsupp.coe_add, Pi.add_apply, sum_inl_single_inr, zero_add]
    by_cases h : a' = a <;> simp [ha_only, h]

private lemma exists_mult_le_three_nsmul {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    (hstrong : IsStrong S) (a : ↥(extraGens S hS)) :
    ∃ e ∈ multSet S, leMonoid S e (3 • a.1) := by
  have ha := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a : GenIdx S hS))
  rw [genVec_inr] at ha
  have h2a0 : 2 • a.1 ≠ 0 := fun h0 ↦ ha.2.1 (funext fun i ↦ by
    have hi := congrFun h0 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; omega)
  have hne : a.1 ≠ 2 • a.1 := fun heq ↦ ha.2.1 (funext fun i ↦ by
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; omega)
  have h3 : a.1 + 2 • a.1 = 3 • a.1 := by
    rw [show (3 : ℕ) • a.1 = 2 • a.1 + a.1 from succ_nsmul a.1 2, add_comm]
  rw [← h3]
  exact (isStrong_iff.mp hstrong) a.1 ha.1 ha.2.1 (2 • a.1) (S.nsmul_mem ha.1 2) h2a0 hne

private lemma exists_fiber_shift_of_leMonoid {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {u_head u_tail : GenIdx S hS →₀ ℕ} {e : Fin p → ℕ} (he : e ∈ multSet S)
    (hle : leMonoid S e (Finsupp.linearCombination ℕ (genVec S hS) u_head)) :
    ∃ (e' : ↥(mult S hS)) (w₀ : GenIdx S hS →₀ ℕ),
      e'.1 = e ∧ Finsupp.single (.inl e') 1 + w₀ + u_tail ∈
        ToricIdeal.fiber (genVec S hS)
          (Finsupp.linearCombination ℕ (genVec S hS) (u_head + u_tail)) := by
  obtain ⟨s, hs, hes⟩ := leMonoid_iff.mp hle
  obtain ⟨w₀, hw₀⟩ := exists_mem_fiber_of_mem hS hs
  refine ⟨⟨e, (mem_mult_iff hS).mpr he⟩, w₀, rfl, ?_⟩
  rw [ToricIdeal.mem_fiber_iff, map_add, map_add, map_add, Finsupp.linearCombination_single,
    one_smul, genVec_inl, ToricIdeal.mem_fiber_iff.mp hw₀, hes]

private lemma ncard_fiber_ge_two_of_shift {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {u : GenIdx S hS →₀ ℕ} (hu_x0 : ∀ e' : ↥(mult S hS), u (.inl e') = 0)
    {e : Fin p → ℕ} (he : e ∈ multSet S)
    (hle : leMonoid S e (Finsupp.linearCombination ℕ (genVec S hS) u)) :
    2 ≤ (ToricIdeal.fiber (genVec S hS)
      (Finsupp.linearCombination ℕ (genVec S hS) u)).ncard := by
  obtain ⟨e', w₀, _, hw⟩ := exists_fiber_shift_of_leMonoid hS (u_tail := 0) he hle
  rw [add_zero] at hw
  have hne : Finsupp.single (.inl e') 1 + w₀ + 0 ≠ u := fun h ↦ by
    have := congrArg (fun x : GenIdx S hS →₀ ℕ ↦ x (.inl e')) h
    simp [hu_x0 e'] at this
  exact (Set.one_lt_ncard (fiber_genVec_finite S hS _)).mpr
    ⟨u, ToricIdeal.mem_fiber_self _ u, Finsupp.single (.inl e') 1 + w₀ + 0, hw, hne.symm⟩

private lemma eq_zero_of_shift_disjoint {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {u u_head u_tail : GenIdx S hS →₀ ℕ} (hu_eq : u = u_head + u_tail)
    (hdisj : ∀ v ∈ ToricIdeal.fiber (genVec S hS)
      (Finsupp.linearCombination ℕ (genVec S hS) u), v ≠ u → Disjoint u.support v.support)
    {e : Fin p → ℕ} (he : e ∈ multSet S)
    (hle : leMonoid S e (Finsupp.linearCombination ℕ (genVec S hS) u_head))
    (hhead0 : ∀ e' : ↥(mult S hS), u_head (.inl e') = 0) : u = u_head := by
  obtain ⟨e', w₀, _, hw⟩ := exists_fiber_shift_of_leMonoid hS (u_tail := u_tail) he hle
  rw [← hu_eq] at hw
  let v := Finsupp.single (.inl e') 1 + w₀ + u_tail
  have hvu : v ≠ u := fun heq ↦ by
    have h1 := congrArg (fun x : GenIdx S hS →₀ ℕ ↦ x (.inl e')) heq
    have hue : u (.inl e') = u_tail (.inl e') := by rw [hu_eq]; simp [hhead0 e']
    simp only [v, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hue] at h1; omega
  have hu_tail0 : u_tail = 0 := by
    by_contra hne0
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne0
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    have hui : 1 ≤ u i := by
      have hi1 := Nat.pos_of_ne_zero hi
      rw [hu_eq]; simp only [Finsupp.coe_add, Pi.add_apply]; omega
    have hvi : v i = 0 := (disjoint_support_iff u v).mp (hdisj v hw hvu) i hui
    simp only [v, Finsupp.coe_add, Pi.add_apply] at hvi; omega
  rw [hu_eq, hu_tail0, add_zero]

private lemma eq_of_fiber_sub_single_inr_singleton {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {hS : S.FG} {u v : GenIdx S hS →₀ ℕ} (a : ↥(extraGens S hS)) (hu : 1 ≤ u (.inr a))
    (hv : 1 ≤ v (.inr a))
    (hfib : v ∈ ToricIdeal.fiber (genVec S hS) (Finsupp.linearCombination ℕ (genVec S hS) u))
    (hcard : (ToricIdeal.fiber (genVec S hS)
      (Finsupp.linearCombination ℕ (genVec S hS) (u - Finsupp.single (.inr a) 1))).ncard = 1) :
    v = u := by
  have hu1 := finsupp_sub_single_add u (.inr a) 1 hu
  have hv1 := finsupp_sub_single_add v (.inr a) 1 hv
  have hlin : Finsupp.linearCombination ℕ (genVec S hS) (v - Finsupp.single (.inr a) 1) =
      Finsupp.linearCombination ℕ (genVec S hS) (u - Finsupp.single (.inr a) 1) := by
    apply add_right_cancel (b := genVec S hS (.inr a))
    calc
      Finsupp.linearCombination ℕ (genVec S hS) (v - Finsupp.single (.inr a) 1) +
          genVec S hS (.inr a)
          = Finsupp.linearCombination ℕ (genVec S hS) v := by
            conv_rhs => rw [← hv1]
            rw [map_add, Finsupp.linearCombination_single, one_smul]
      _ = Finsupp.linearCombination ℕ (genVec S hS) u := ToricIdeal.mem_fiber_iff.mp hfib
      _ = Finsupp.linearCombination ℕ (genVec S hS) (u - Finsupp.single (.inr a) 1) +
          genVec S hS (.inr a) := by
            conv_lhs => rw [← hu1]
            rw [map_add, Finsupp.linearCombination_single, one_smul]
  obtain ⟨z, hsing⟩ := Set.ncard_eq_one.mp hcard
  have hz1 : u - Finsupp.single (.inr a) 1 = z :=
    Set.mem_singleton_iff.mp (hsing ▸ ToricIdeal.mem_fiber_self _ _)
  have hz2 : v - Finsupp.single (.inr a) 1 = z :=
    Set.mem_singleton_iff.mp (hsing ▸ ToricIdeal.mem_fiber_iff.mpr hlin)
  rw [← hv1, ← hu1, hz1, hz2]

private lemma fiber_ncard_eq_one_sub_inl {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {hS : S.FG} {m : Fin p → ℕ} (e : ↥(mult S hS))
    (hcard : (ToricIdeal.fiber (genVec S hS) (m + e.1)).ncard = 1)
    (u₀' : GenIdx S hS →₀ ℕ) (hu₀' : u₀' ∈ ToricIdeal.fiber (genVec S hS) m) :
    (ToricIdeal.fiber (genVec S hS) m).ncard = 1 := by
  obtain ⟨z, hsing⟩ := Set.ncard_eq_one.mp hcard
  have hmem_z : u₀' + Finsupp.single (.inl e) 1 ∈ ToricIdeal.fiber (genVec S hS) (m + e.1) := by
    rw [ToricIdeal.mem_fiber_iff, map_add, ToricIdeal.mem_fiber_iff.mp hu₀',
      Finsupp.linearCombination_single, one_smul, genVec_inl]
  have h1 : u₀' + Finsupp.single (.inl e) 1 = z := Set.mem_singleton_iff.mp (hsing ▸ hmem_z)
  have hm_sing : ToricIdeal.fiber (genVec S hS) m = {u₀'} := by
    ext w; rw [Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ hu₀'⟩
    have hw_mem : w + Finsupp.single (.inl e) 1 ∈ ToricIdeal.fiber (genVec S hS) (m + e.1) := by
      rw [ToricIdeal.mem_fiber_iff, map_add, ToricIdeal.mem_fiber_iff.mp hw,
        Finsupp.linearCombination_single, one_smul, genVec_inl]
    exact add_right_cancel ((Set.mem_singleton_iff.mp (hsing ▸ hw_mem)).trans h1.symm)
  rw [hm_sing, Set.ncard_singleton]

private lemma indisp_of_y_pair {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) {k : Type*} [Field k] {a₁ a₂ : ↥(extraGens S hS)} (hne : a₁ ≠ a₂) :
    ToricIdeal.IsIndispensableMonomial k (genVec S hS)
      (Finsupp.single (.inr a₁) 1 + Finsupp.single (.inr a₂) 1) := by
  let u : GenIdx S hS →₀ ℕ := Finsupp.single (.inr a₁) 1 + Finsupp.single (.inr a₂) 1
  have ha₁ := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a₁ : GenIdx S hS))
  have ha₂ := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a₂ : GenIdx S hS))
  rw [genVec_inr] at ha₁ ha₂
  obtain ⟨e, he_mult, hele⟩ :=
    (isStrong_iff.mp hstrong) a₁.1 ha₁.1 ha₁.2.1 a₂.1 ha₂.1 ha₂.2.1 (fun h ↦ hne (Subtype.ext h))
  refine (ToricIdeal.isIndispensableMonomial_iff (coordSumHom p)
    (coordSumHom_genVec_pos S hS) u).mpr ⟨ncard_fiber_ge_two_of_shift hS
      (fun e' ↦ by simp [u]) he_mult (by simpa [u] using hele), fun v hv hvu ↦ ?_⟩
  rw [disjoint_support_iff]; intro i hi
  have hi_cases : i = .inr a₁ ∨ i = .inr a₂ := by
    by_contra hno; push Not at hno; simp [u, hno.1, hno.2] at hi
  rcases hi_cases with rfl | rfl <;> by_contra hvi
  · have hsub : u - Finsupp.single (.inr a₁) 1 = Finsupp.single (.inr a₂) 1 := by
      ext j; by_cases hj : j = .inr a₁ <;> simp [u, hj, hne.symm]
    have hcard1 : (ToricIdeal.fiber (genVec S hS) (Finsupp.linearCombination ℕ (genVec S hS)
        (u - Finsupp.single (.inr a₁) 1))).ncard = 1 := by
      rw [hsub, Finsupp.linearCombination_single, one_smul, fiber_msg_eq_singleton,
        Set.ncard_singleton]
    exact hvu (eq_of_fiber_sub_single_inr_singleton a₁ (by simp [u, hne])
      (Nat.pos_of_ne_zero hvi) hv hcard1)
  · have hsub : u - Finsupp.single (.inr a₂) 1 = Finsupp.single (.inr a₁) 1 := by
      ext j; by_cases hj : j = .inr a₂ <;> simp [u, hj, hne]
    have hcard1 : (ToricIdeal.fiber (genVec S hS) (Finsupp.linearCombination ℕ (genVec S hS)
        (u - Finsupp.single (.inr a₂) 1))).ncard = 1 := by
      rw [hsub, Finsupp.linearCombination_single, one_smul, fiber_msg_eq_singleton,
        Set.ncard_singleton]
    exact hvu (eq_of_fiber_sub_single_inr_singleton a₂ (by simp [u, hne.symm])
      (Nat.pos_of_ne_zero hvi) hv hcard1)

private lemma indisp_of_y_sq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {k : Type*} [Field k] {a : ↥(extraGens S hS)} (hnap : 2 • a.1 ∉ apSet S (multSet S)) :
    ToricIdeal.IsIndispensableMonomial k (genVec S hS) (Finsupp.single (.inr a) 2) := by
  let u : GenIdx S hS →₀ ℕ := Finsupp.single (.inr a) 2
  have ha := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a : GenIdx S hS))
  rw [genVec_inr] at ha
  rw [mem_apSet_iff] at hnap; push Not at hnap
  obtain ⟨e, he_mult, hele⟩ := hnap (S.nsmul_mem ha.1 2)
  refine (ToricIdeal.isIndispensableMonomial_iff (coordSumHom p)
    (coordSumHom_genVec_pos S hS) u).mpr ⟨ncard_fiber_ge_two_of_shift hS
      (fun e' ↦ by simp [u]) he_mult (by simpa [u] using hele), fun v hv hvu ↦ ?_⟩
  rw [disjoint_support_iff]; intro i hi
  have hi_eq : i = .inr a := by by_contra hne; simp [u, hne] at hi
  subst hi_eq; by_contra hva
  have hsub : u - Finsupp.single (.inr a) 1 = Finsupp.single (.inr a) 1 := by
    ext j; by_cases hj : j = .inr a <;> simp [u, hj]
  have hcard1 : (ToricIdeal.fiber (genVec S hS) (Finsupp.linearCombination ℕ (genVec S hS)
      (u - Finsupp.single (.inr a) 1))).ncard = 1 := by
    rw [hsub, Finsupp.linearCombination_single, one_smul, fiber_msg_eq_singleton,
      Set.ncard_singleton]
  exact hvu (eq_of_fiber_sub_single_inr_singleton a (by simp [u]) (Nat.pos_of_ne_zero hva) hv
    hcard1)

private lemma indisp_of_y_cube {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) {k : Type*} [Field k] {a : ↥(extraGens S hS)}
    (hap : 2 • a.1 ∈ apSet S (multSet S)) :
    ToricIdeal.IsIndispensableMonomial k (genVec S hS) (Finsupp.single (.inr a) 3) := by
  let u : GenIdx S hS →₀ ℕ := Finsupp.single (.inr a) 3
  obtain ⟨e, he_mult, hele⟩ := exists_mult_le_three_nsmul (hS := hS) hstrong a
  refine (ToricIdeal.isIndispensableMonomial_iff (coordSumHom p)
    (coordSumHom_genVec_pos S hS) u).mpr ⟨ncard_fiber_ge_two_of_shift hS
      (fun e' ↦ by simp [u]) he_mult (by simpa [u] using hele), fun v hv hvu ↦ ?_⟩
  rw [disjoint_support_iff]; intro i hi
  have hi_eq : i = .inr a := by by_contra hne; simp [u, hne] at hi
  subst hi_eq; by_contra hva
  have hsub : u - Finsupp.single (.inr a) 1 = Finsupp.single (.inr a) 2 := by
    ext j; by_cases hj : j = .inr a <;> simp [u, hj]
  have hcard1 : (ToricIdeal.fiber (genVec S hS) (Finsupp.linearCombination ℕ (genVec S hS)
      (u - Finsupp.single (.inr a) 1))).ncard = 1 := by
    rw [hsub, Finsupp.linearCombination_single, genVec_inr]
    exact fiber_ncard_eq_one_of_mem_apSet hS hstrong hap
  exact hvu (eq_of_fiber_sub_single_inr_singleton a (by simp [u]) (Nat.pos_of_ne_zero hva) hv
    hcard1)

private lemma indisp_of_x_y_pow {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {k : Type*} [Field k] (a : ↥(extraGens S hS)) (β : ℕ) (hβ : 1 ≤ β)
    (L : Set (↥(mult S hS) → ℕ))
    (hL : ∀ α : ↥(mult S hS) → ℕ, α ∈ L ↔
      2 ≤ (ToricIdeal.fiber (genVec S hS) ((∑ e, α e • e.1) + β • a.1)).ncard ∧
      (ToricIdeal.fiber (genVec S hS) ((∑ e, α e • e.1) + (β - 1) • a.1)).ncard = 1)
    {ω : ↥(mult S hS) → ℕ} (hω : ω ∈ minPosetBasis L) :
    ToricIdeal.IsIndispensableMonomial k (genVec S hS)
      ((∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) + Finsupp.single (.inr a) β) := by
  let xω := ∑ e : ↥(mult S hS), Finsupp.single (.inl e : GenIdx S hS) (ω e)
  let u := xω + Finsupp.single (.inr a) β
  obtain ⟨hω_L, hω_min⟩ := mem_minPosetBasis_iff.mp hω
  obtain ⟨hcard_m, hcard_m1⟩ := (hL ω).mp hω_L
  have hm : Finsupp.linearCombination ℕ (genVec S hS) u =
      (∑ e : ↥(mult S hS), ω e • e.1) + β • a.1 := by
    dsimp only [u, xω]; rw [map_add, linearCombination_sum_inl, Finsupp.linearCombination_single,
      genVec_inr]
  refine (ToricIdeal.isIndispensableMonomial_iff (coordSumHom p)
    (coordSumHom_genVec_pos S hS) u).mpr ⟨hm ▸ hcard_m, fun v hv hvu ↦ ?_⟩
  rw [hm, ToricIdeal.mem_fiber_iff] at hv
  rw [disjoint_support_iff]
  have hv_a_zero : v (.inr a) = 0 := by
    by_contra hva
    have hu_sub : u - Finsupp.single (.inr a) 1 = xω + Finsupp.single (.inr a) (β - 1) := by
      ext j; rcases j with e | a'
      · simp [u, xω]
      · by_cases h : a' = a <;> simp [u, xω, h]
    have hcard_u : (ToricIdeal.fiber (genVec S hS) (Finsupp.linearCombination ℕ (genVec S hS)
        (u - Finsupp.single (.inr a) 1))).ncard = 1 := by
      rw [hu_sub, map_add, linearCombination_sum_inl, Finsupp.linearCombination_single, genVec_inr]
      exact hcard_m1
    have hu_ge : 1 ≤ u (.inr a) := by
      dsimp only [u, xω]; rw [Finsupp.coe_add, Pi.add_apply, sum_inl_single_inr]; simpa using hβ
    exact hvu (eq_of_fiber_sub_single_inr_singleton a hu_ge (Nat.pos_of_ne_zero hva)
      (hm.symm ▸ hv) hcard_u)
  intro i hi
  rcases i with e | a'
  · by_contra hve
    have hωe : 1 ≤ ω e := by
      dsimp only [u, xω] at hi
      rw [Finsupp.coe_add, Pi.add_apply, sum_inl_single_inl] at hi; simpa using hi
    let ω' : ↥(mult S hS) → ℕ := fun e' ↦ if e' = e then ω e - 1 else ω e'
    have hω'_le : ω' ≤ ω := fun e' ↦ by by_cases h : e' = e <;> simp [ω', h]
    have hω'_ne : ω' ≠ ω := fun h ↦ by
      have heq := congrFun h e; simp only [ω', ↓reduceIte] at heq; omega
    have hm₀_split : (∑ e', ω e' • e'.1) = (∑ e', ω' e' • e'.1) + e.1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun e' : ↥(mult S hS) ↦ ω e' • e'.1)
        (Finset.mem_univ e), ← Finset.add_sum_erase Finset.univ
        (fun e' : ↥(mult S hS) ↦ ω' e' • e'.1) (Finset.mem_univ e)]
      have her : ∑ e' ∈ Finset.univ.erase e, ω' e' • e'.1 =
          ∑ e' ∈ Finset.univ.erase e, ω e' • e'.1 :=
        Finset.sum_congr rfl fun e' he' ↦ by simp [ω', (Finset.mem_erase.mp he').1]
      rw [her]; simp only [ω', ↓reduceIte]
      have hdec : ω e • e.1 = (ω e - 1) • e.1 + e.1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hωe, add_nsmul, one_smul]
      rw [hdec]; abel
    have h1 := finsupp_sub_single_add v (.inl e) 1 (Nat.pos_of_ne_zero hve)
    have hv'_fib : v - Finsupp.single (.inl e) 1 ∈
        ToricIdeal.fiber (genVec S hS) ((∑ e', ω' e' • e'.1) + β • a.1) := by
      rw [ToricIdeal.mem_fiber_iff]
      have h2 := congrArg (Finsupp.linearCombination ℕ (genVec S hS)) h1
      rw [map_add, Finsupp.linearCombination_single, one_smul, genVec_inl, hv, hm₀_split,
        add_right_comm] at h2
      exact add_right_cancel h2
    let xω' := ∑ e' : ↥(mult S hS), Finsupp.single (.inl e' : GenIdx S hS) (ω' e')
    have hu'_fib : xω' + Finsupp.single (.inr a) β ∈
        ToricIdeal.fiber (genVec S hS) ((∑ e', ω' e' • e'.1) + β • a.1) := by
      rw [ToricIdeal.mem_fiber_iff]; dsimp only [xω']
      rw [map_add, linearCombination_sum_inl, Finsupp.linearCombination_single, genVec_inr]
    have hv'_ne : v - Finsupp.single (.inl e) 1 ≠ xω' + Finsupp.single (.inr a) β := fun heq ↦ by
      have hval := congrArg (fun w : GenIdx S hS →₀ ℕ ↦ w (.inr a)) heq
      dsimp only [xω'] at hval
      rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply, sum_inl_single_inr,
        Finsupp.single_eq_same] at hval
      simp [hv_a_zero] at hval; omega
    have hcard_m' := (Set.one_lt_ncard (fiber_genVec_finite S hS _)).mpr
      ⟨_, hu'_fib, _, hv'_fib, hv'_ne.symm⟩
    have hfib1' : xω' + Finsupp.single (.inr a) (β - 1) ∈
        ToricIdeal.fiber (genVec S hS) ((∑ e', ω' e' • e'.1) + (β - 1) • a.1) := by
      rw [ToricIdeal.mem_fiber_iff]; dsimp only [xω']
      rw [map_add, linearCombination_sum_inl, Finsupp.linearCombination_single, genVec_inr]
    have hcard_m1' := fiber_ncard_eq_one_sub_inl e
      (by rw [add_right_comm, ← hm₀_split]; exact hcard_m1) _ hfib1'
    exact hω'_ne (hω_min ω' ((hL ω').mpr ⟨hcard_m', hcard_m1'⟩) hω'_le)
  · have ha' : a' = a := by
      by_contra hne
      dsimp only [u, xω] at hi
      rw [Finsupp.coe_add, Pi.add_apply, sum_inl_single_inr] at hi; simp [hne] at hi
    subst ha'; exact hv_a_zero

private lemma indisp_y_forward {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) {k : Type*} [Field k] {u : GenIdx S hS →₀ ℕ}
    (hu : ∃ a : ↥(extraGens S hS), 1 ≤ u (.inr a))
    (hind : ToricIdeal.IsIndispensableMonomial k (genVec S hS) u) :
    (∃ a₁ a₂ : ↥(extraGens S hS), a₁ ≠ a₂ ∧
      u = Finsupp.single (.inr a₁) 1 + Finsupp.single (.inr a₂) 1) ∨
    (∃ a : ↥(extraGens S hS), 2 • a.1 ∉ apSet S (multSet S) ∧
      u = Finsupp.single (.inr a) 2) ∨
    (∃ a : ↥(extraGens S hS), 2 • a.1 ∈ apSet S (multSet S) ∧
      u = Finsupp.single (.inr a) 3) ∨
    (∃ a : ↥(extraGens S hS), ∃ ω ∈ minPosetBasis (tSet S hS a),
      u = (∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) +
        Finsupp.single (.inr a) 1) ∨
    (∃ a : ↥(extraGens S hS), ∃ ω ∈ minPosetBasis (tPrimeSet S hS a),
      2 • a.1 ∈ apSet S (multSet S) ∧
      u = (∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) +
        Finsupp.single (.inr a) 2) := by
  obtain ⟨hcard, hdisj⟩ := (ToricIdeal.isIndispensableMonomial_iff (coordSumHom p)
    (coordSumHom_genVec_pos S hS) u).mp hind
  have hdisj' : ∀ v ∈ ToricIdeal.fiber (genVec S hS)
      (Finsupp.linearCombination ℕ (genVec S hS) u), v ≠ u → ∀ i, 1 ≤ u i → v i = 0 :=
    fun v hv hvu ↦ (disjoint_support_iff u v).mp (hdisj v hv hvu)
  by_cases htwo : ∃ a₁ a₂ : ↥(extraGens S hS), a₁ ≠ a₂ ∧ 1 ≤ u (.inr a₁) ∧ 1 ≤ u (.inr a₂)
  · obtain ⟨a₁, a₂, hne, h1, h2⟩ := htwo
    have hu_eq := (finsupp_sub_two_singles_add u (Sum.inr_injective.ne hne) h1 h2).symm
    have ha₁ := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a₁ : GenIdx S hS))
    have ha₂ := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a₂ : GenIdx S hS))
    rw [genVec_inr] at ha₁ ha₂
    obtain ⟨e, he_mult, hele⟩ :=
      (isStrong_iff.mp hstrong) a₁.1 ha₁.1 ha₁.2.1 a₂.1 ha₂.1 ha₂.2.1 (fun h ↦ hne (Subtype.ext h))
    exact Or.inl ⟨a₁, a₂, hne, eq_zero_of_shift_disjoint hS hu_eq hdisj he_mult
      (by simpa using hele) (fun e' ↦ by simp)⟩
  · push Not at htwo
    obtain ⟨a, ha_pos⟩ := hu
    have ha_only : ∀ a' : ↥(extraGens S hS), a' ≠ a → u (.inr a') = 0 := fun a' ha' ↦ by
      by_contra h0; exact absurd (Nat.pos_of_ne_zero h0) (not_le.mpr (htwo a a' ha'.symm ha_pos))
    let ω : ↥(mult S hS) → ℕ := fun e ↦ u (.inl e)
    let xω : GenIdx S hS →₀ ℕ := ∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)
    have hu_split : u = xω + Finsupp.single (.inr a) (u (.inr a)) :=
      finsupp_eq_sum_inl_add_single_inr ha_only
    have hω_in (β : ℕ) (L : Set (↥(mult S hS) → ℕ))
        (hL : ∀ α : ↥(mult S hS) → ℕ, α ∈ L ↔
          2 ≤ (ToricIdeal.fiber (genVec S hS) ((∑ e, α e • e.1) + β • a.1)).ncard ∧
          (ToricIdeal.fiber (genVec S hS) ((∑ e, α e • e.1) + (β - 1) • a.1)).ncard = 1)
        (hβ1 : 1 ≤ β) (hβu : u (.inr a) = β) : ω ∈ minPosetBasis L := by
      have hm_eq : Finsupp.linearCombination ℕ (genVec S hS) u = (∑ e, ω e • e.1) + β • a.1 := by
        conv_lhs => rw [hu_split, hβu]
        rw [map_add, linearCombination_sum_inl, Finsupp.linearCombination_single, genVec_inr]
      have hcard1 : (ToricIdeal.fiber (genVec S hS)
          ((∑ e, ω e • e.1) + (β - 1) • a.1)).ncard = 1 := by
        by_contra hne1
        have hmem_sub : xω + Finsupp.single (.inr a) (β - 1) ∈
            ToricIdeal.fiber (genVec S hS) ((∑ e, ω e • e.1) + (β - 1) • a.1) := by
          rw [ToricIdeal.mem_fiber_iff, map_add, linearCombination_sum_inl,
            Finsupp.linearCombination_single, genVec_inr]
        have hpos := (Set.ncard_pos (fiber_genVec_finite S hS
          ((∑ e, ω e • e.1) + (β - 1) • a.1))).mpr ⟨_, hmem_sub⟩
        have hlt : 1 < (ToricIdeal.fiber (genVec S hS)
            ((∑ e, ω e • e.1) + (β - 1) • a.1)).ncard := by omega
        obtain ⟨n₁, hn₁, n₂, hn₂, hn₁₂⟩ := (Set.one_lt_ncard (fiber_genVec_finite S hS _)).mp hlt
        have hnot (n : GenIdx S hS →₀ ℕ) (hn : n ∈ ToricIdeal.fiber (genVec S hS)
            ((∑ e, ω e • e.1) + (β - 1) • a.1)) : n + Finsupp.single (.inr a) 1 = u := by
          by_contra hne
          have hadd : n + Finsupp.single (.inr a) 1 ∈
              ToricIdeal.fiber (genVec S hS) (Finsupp.linearCombination ℕ (genVec S hS) u) := by
            rw [hm_eq, ToricIdeal.mem_fiber_iff, map_add, ToricIdeal.mem_fiber_iff.mp hn,
              Finsupp.linearCombination_single, one_smul, genVec_inr, add_assoc,
              show (β - 1) • a.1 + a.1 = β • a.1 by
                conv_rhs => rw [← Nat.sub_add_cancel hβ1, add_nsmul, one_smul]]
          have h0 := hdisj' (n + Finsupp.single (.inr a) 1) hadd hne (.inr a) ha_pos
          simp at h0
        exact hn₁₂ (add_right_cancel ((hnot n₁ hn₁).trans (hnot n₂ hn₂).symm))
      refine mem_minPosetBasis_iff.mpr ⟨(hL ω).mpr ⟨hm_eq ▸ hcard, hcard1⟩,
        fun ω' hω'_mem hle ↦ ?_⟩
      by_contra hne
      obtain ⟨e₀, he₀⟩ : ∃ e₀ : ↥(mult S hS), ω' e₀ < ω e₀ := by
        by_contra hno; push Not at hno
        exact hne (funext fun e ↦ le_antisymm (hle e) (hno e))
      have hlt' : 1 < (ToricIdeal.fiber (genVec S hS) ((∑ e, ω' e • e.1) + β • a.1)).ncard :=
        ((hL ω').mp hω'_mem).1
      obtain ⟨n₁, hn₁, n₂, hn₂, hn₁₂⟩ := (Set.one_lt_ncard (fiber_genVec_finite S hS _)).mp hlt'
      let δω : GenIdx S hS →₀ ℕ := ∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e - ω' e)
      have hω_dec : (∑ e, ω e • e.1) = (∑ e, (ω e - ω' e) • e.1) + ∑ e, ω' e • e.1 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [← add_nsmul, Nat.sub_add_cancel (hle e)]
      have hnot (n : GenIdx S hS →₀ ℕ) (hn : n ∈ ToricIdeal.fiber (genVec S hS)
          ((∑ e, ω' e • e.1) + β • a.1)) : δω + n = u := by
        by_contra hne_u
        have hadd : δω + n ∈ ToricIdeal.fiber (genVec S hS)
            (Finsupp.linearCombination ℕ (genVec S hS) u) := by
          rw [hm_eq, ToricIdeal.mem_fiber_iff, map_add, linearCombination_sum_inl,
            ToricIdeal.mem_fiber_iff.mp hn, ← add_assoc, ← hω_dec]
        have h0 := hdisj' (δω + n) hadd hne_u (.inl e₀) (by change 1 ≤ ω e₀; omega)
        simp only [δω, Finsupp.coe_add, Pi.add_apply, sum_inl_single_inl] at h0; omega
      exact hn₁₂ (add_left_cancel ((hnot n₁ hn₁).trans (hnot n₂ hn₂).symm))
    by_cases hap : 2 • a.1 ∈ apSet S (multSet S)
    · have hcases : u (.inr a) = 1 ∨ u (.inr a) = 2 ∨ 3 ≤ u (.inr a) := by omega
      rcases hcases with hu1 | hu2 | hu3
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ω,
          hω_in 1 (tSet S hS a) (fun α ↦ by simp [mem_tSet_iff]) le_rfl hu1, hu1 ▸ hu_split⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ω,
          hω_in 2 (tPrimeSet S hS a) (fun α ↦ by simp [mem_tPrimeSet_iff]) (by norm_num) hu2,
          hap, hu2 ▸ hu_split⟩)))
      · obtain ⟨e, he_mult, hele⟩ := exists_mult_le_three_nsmul (hS := hS) hstrong a
        have hu_eq : u = Finsupp.single (.inr a) 3 + (u - Finsupp.single (.inr a) 3) := by
          rw [add_comm]; exact (finsupp_sub_single_add u (.inr a) 3 hu3).symm
        exact Or.inr (Or.inr (Or.inl ⟨a, hap, eq_zero_of_shift_disjoint hS hu_eq hdisj he_mult
          (by simpa using hele) (fun e' ↦ by simp)⟩))
    · have hcases : u (.inr a) = 1 ∨ 2 ≤ u (.inr a) := by omega
      rcases hcases with hu1 | hu2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ω,
          hω_in 1 (tSet S hS a) (fun α ↦ by simp [mem_tSet_iff]) le_rfl hu1, hu1 ▸ hu_split⟩)))
      · have ha := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a : GenIdx S hS))
        rw [genVec_inr] at ha
        have hap' := hap; rw [mem_apSet_iff] at hap'; push Not at hap'
        obtain ⟨e, he_mult, hele⟩ := hap' (S.nsmul_mem ha.1 2)
        have hu_eq : u = Finsupp.single (.inr a) 2 + (u - Finsupp.single (.inr a) 2) := by
          rw [add_comm]; exact (finsupp_sub_single_add u (.inr a) 2 hu2).symm
        exact Or.inr (Or.inl ⟨a, hap, eq_zero_of_shift_disjoint hS hu_eq hdisj he_mult
          (by simpa using hele) (fun e' ↦ by simp)⟩)

/-- Theorem `\ref{TheoremYiYj}`: for a strong affine semigroup `S`, an exponent `u` involving at
least one `y`-variable (`∃ a, 1 ≤ u (.inr a)`) is an indispensable monomial of
`TauCeti.toricIdeal k (genVec S hS)` if and only if it belongs to one of the five families
$y_i y_j$ ($i \neq j$), $y_i^2$ ($2a_i \notin \mathrm{Ap}(S, E)$), $y_i^3$
($2a_i \in \mathrm{Ap}(S, E)$), $X^\omega y_j$ ($\omega \in \mathrm{Hilb}(T_j)$), or
$X^\omega y_j^2$ ($2a_j \in \mathrm{Ap}(S, E)$, $\omega \in \mathrm{Hilb}(T'_j)$). -/
theorem isIndispensableMonomial_y_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) {k : Type*} [Field k] {u : GenIdx S hS →₀ ℕ}
    (hu : ∃ a : ↥(extraGens S hS), 1 ≤ u (.inr a)) :
    ToricIdeal.IsIndispensableMonomial k (genVec S hS) u ↔
      (∃ a₁ a₂ : ↥(extraGens S hS), a₁ ≠ a₂ ∧
        u = Finsupp.single (.inr a₁) 1 + Finsupp.single (.inr a₂) 1) ∨
      (∃ a : ↥(extraGens S hS), 2 • a.1 ∉ apSet S (multSet S) ∧
        u = Finsupp.single (.inr a) 2) ∨
      (∃ a : ↥(extraGens S hS), 2 • a.1 ∈ apSet S (multSet S) ∧
        u = Finsupp.single (.inr a) 3) ∨
      (∃ a : ↥(extraGens S hS), ∃ ω ∈ minPosetBasis (tSet S hS a),
        u = (∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) +
          Finsupp.single (.inr a) 1) ∨
      (∃ a : ↥(extraGens S hS), ∃ ω ∈ minPosetBasis (tPrimeSet S hS a),
        2 • a.1 ∈ apSet S (multSet S) ∧
        u = (∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) +
          Finsupp.single (.inr a) 2) := by
  refine ⟨indisp_y_forward hS hstrong hu, ?_⟩
  rintro (⟨a₁, a₂, hne, rfl⟩ | ⟨a, hnap, rfl⟩ | ⟨a, hap, rfl⟩ |
    ⟨a, ω, hω, rfl⟩ | ⟨a, ω, hω, _, rfl⟩)
  · exact indisp_of_y_pair hS hstrong hne
  · exact indisp_of_y_sq hS hnap
  · exact indisp_of_y_cube hS hstrong hap
  · exact indisp_of_x_y_pow hS a 1 le_rfl (tSet S hS a) (fun α ↦ by simp [mem_tSet_iff]) hω
  · exact indisp_of_x_y_pow hS a 2 (by norm_num) (tPrimeSet S hS a)
      (fun α ↦ by simp [mem_tPrimeSet_iff]) hω

/-- Corollary `\ref{CorollaryYiYj}`: when `S` is special strong (for all nonzero `x, y ∈ S` there
exists `e ∈ multSet S` with `leMonoid S e (x + y)`), the indispensable monomials involving at
least one `y`-variable are precisely `y_i y_j` (all `i, j`) and `X^ω y_j`
(`ω ∈ Hilb(T_j)`). -/
theorem isIndispensableMonomial_y_of_specialStrong_iff {p : ℕ}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hspec : ∀ x ∈ S, x ≠ 0 → ∀ y ∈ S, y ≠ 0 → ∃ e ∈ multSet S, leMonoid S e (x + y))
    {k : Type*} [Field k] {u : GenIdx S hS →₀ ℕ}
    (hu : ∃ a : ↥(extraGens S hS), 1 ≤ u (.inr a)) :
    ToricIdeal.IsIndispensableMonomial k (genVec S hS) u ↔
      (∃ a₁ a₂ : ↥(extraGens S hS),
        u = Finsupp.single (.inr a₁) 1 + Finsupp.single (.inr a₂) 1) ∨
      (∃ a : ↥(extraGens S hS), ∃ ω ∈ minPosetBasis (tSet S hS a),
        u = (∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) +
          Finsupp.single (.inr a) 1) := by
  have hstrong : IsStrong S := isStrong_iff.mpr fun x hx hx0 y hy hy0 _ ↦ hspec x hx hx0 y hy hy0
  have hnot_ap : ∀ a : ↥(extraGens S hS), 2 • a.1 ∉ apSet S (multSet S) := fun a hap ↦ by
    have ha := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a : GenIdx S hS))
    rw [genVec_inr] at ha
    obtain ⟨e, he_mult, hele⟩ := hspec a.1 ha.1 ha.2.1 a.1 ha.1 ha.2.1
    rw [← two_nsmul] at hele
    exact (mem_apSet_iff.mp hap).2 e he_mult hele
  rw [isIndispensableMonomial_y_iff hS hstrong hu]
  constructor
  · rintro (⟨a₁, a₂, _, h⟩ | ⟨a, _, h⟩ | ⟨a, hap, _⟩ | h | ⟨a, _, _, hap, _⟩)
    · exact Or.inl ⟨a₁, a₂, h⟩
    · exact Or.inl ⟨a, a, by rw [h, ← Finsupp.single_add]⟩
    · exact (hnot_ap a hap).elim
    · exact Or.inr h
    · exact (hnot_ap a hap).elim
  · rintro (⟨a₁, a₂, h⟩ | h)
    · by_cases hne : a₁ = a₂
      · subst hne; exact Or.inr (Or.inl ⟨a₁, hnot_ap a₁, by rw [h, ← Finsupp.single_add]⟩)
      · exact Or.inl ⟨a₁, a₂, hne, h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- Corollary `\ref{CorollaryYiYj}` (stated directly in terms of `IsSpecialStrong S`). -/
theorem isIndispensableMonomial_y_of_isSpecialStrong {p : ℕ}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) (hspec : IsSpecialStrong S)
    {k : Type*} [Field k] {u : GenIdx S hS →₀ ℕ}
    (hu : ∃ a : ↥(extraGens S hS), 1 ≤ u (.inr a)) :
    ToricIdeal.IsIndispensableMonomial k (genVec S hS) u ↔
      (∃ a₁ a₂ : ↥(extraGens S hS),
        u = Finsupp.single (.inr a₁) 1 + Finsupp.single (.inr a₂) 1) ∨
      (∃ a : ↥(extraGens S hS), ∃ ω ∈ minPosetBasis (tSet S hS a),
        u = (∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) +
          Finsupp.single (.inr a) 1) :=
  isIndispensableMonomial_y_of_specialStrong_iff hS (isSpecialStrong_iff.mp hspec) hu

end TheoremYiYj

/-! ### Simplicial Strong and Cohen–Macaulay Semigroups -/

section SimplicialAndCM

/-- Simplicial condition with `|Mult(S)| = p`: `S` has exactly `p` multiplicities that are
`ℚ`-linearly independent via `natToRat p`, and every `s ∈ S` has a positive integer multiple in
`AddSubmonoid.closure (multSet S)`. -/
def IsSimplicialStrongWithCardMult {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    Prop :=
  (mult S hS).card = p ∧
    LinearIndependent ℚ (fun e : ↥(mult S hS) ↦ natToRat p e.1) ∧
    ∀ s ∈ S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (multSet S)

/-- Definitional unfolding of `IsSimplicialStrongWithCardMult`. -/
theorem isSimplicialStrongWithCardMult_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    IsSimplicialStrongWithCardMult S hS =
      ((mult S hS).card = p ∧
        LinearIndependent ℚ (fun e : ↥(mult S hS) ↦ natToRat p e.1) ∧
        ∀ s ∈ S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (multSet S)) := by
  rw [IsSimplicialStrongWithCardMult]

lemma isSimplicialStrongWithCardMult_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG} :
    IsSimplicialStrongWithCardMult S hS ↔
      (mult S hS).card = p ∧
        LinearIndependent ℚ (fun e : ↥(mult S hS) ↦ natToRat p e.1) ∧
        ∀ s ∈ S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (multSet S) := by
  rw [isSimplicialStrongWithCardMult_def]

private lemma exists_coeffs_closure_mult {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {x : Fin p → ℕ} (hx : x ∈ AddSubmonoid.closure (multSet S)) :
    ∃ c : ↥(mult S hS) → ℕ, x = ∑ e : ↥(mult S hS), c e • e.1 := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    classical
    exact ⟨fun e ↦ if e = ⟨y, (mem_mult_iff hS).mpr hy⟩ then 1 else 0, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ iha ihb =>
    obtain ⟨c₁, rfl⟩ := iha; obtain ⟨c₂, rfl⟩ := ihb
    exact ⟨fun e ↦ c₁ e + c₂ e, by ext i; simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]⟩

private lemma v_inl_eq_zero_of_indisp_x {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hsimp : IsSimplicialStrongWithCardMult S hS) {k : Type*} [Field k]
    {u : GenIdx S hS →₀ ℕ} (hu_no_y : ∀ a : ↥(extraGens S hS), u (.inr a) = 0)
    (hind : ToricIdeal.IsIndispensableMonomial k (genVec S hS) u)
    {v : GenIdx S hS →₀ ℕ}
    (hv : v ∈ ToricIdeal.fiber (genVec S hS) (Finsupp.linearCombination ℕ (genVec S hS) u))
    (hvu : v ≠ u) (e : ↥(mult S hS)) : v (.inl e) = 0 := by
  obtain ⟨_, hdisj⟩ := (ToricIdeal.isIndispensableMonomial_iff (coordSumHom p)
    (coordSumHom_genVec_pos S hS) u).mp hind
  by_cases hue : 1 ≤ u (.inl e)
  · exact (disjoint_support_iff u v).mp (hdisj v hv hvu) (.inl e) hue
  · have hue0 : u (.inl e) = 0 := by omega
    obtain ⟨_, h_indep, h_span⟩ := isSimplicialStrongWithCardMult_iff.mp hsimp
    have hrat_a : ∀ a : ↥(extraGens S hS), ∃ q : ↥(mult S hS) → ℚ, (∀ e', 0 ≤ q e') ∧
        natToRat p a.1 = ∑ e' : ↥(mult S hS), q e' • natToRat p e'.1 := by
      intro a
      obtain ⟨N, hN, hNa⟩ := h_span a.1
        (msgSet_subset S (mem_extraGensSet_iff.mp ((mem_extraGens_iff hS).mp a.2)).1)
      obtain ⟨c, hc⟩ := exists_coeffs_closure_mult hS hNa
      refine ⟨fun e' ↦ (c e' : ℚ) / (N : ℚ),
        fun e' ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
      apply smul_right_injective (Fin p → ℚ) ((Nat.cast_ne_zero (R := ℚ)).mpr hN.ne')
      dsimp only
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hc, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun e' _ ↦ by
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
          mul_div_cancel₀ _ ((Nat.cast_ne_zero (R := ℚ)).mpr hN.ne')]
    choose q hq_nn hq_eq using hrat_a
    have hdeg_rat := congrArg (natToRat p) (ToricIdeal.mem_fiber_iff.mp hv).symm
    rw [linearCombination_genVec_eq_sum u, linearCombination_genVec_eq_sum v] at hdeg_rat
    have hu_y0 : (∑ a : ↥(extraGens S hS), u (.inr a) • a.1) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [hu_no_y a]
    have hlhs : natToRat p ((∑ e', u (.inl e') • e'.1) +
        ∑ a : ↥(extraGens S hS), u (.inr a) • a.1) =
        ∑ e', (u (.inl e') : ℚ) • natToRat p e'.1 := by
      rw [hu_y0, add_zero, map_sum]
      exact Finset.sum_congr rfl fun e' _ ↦ by rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
    have hrhs : natToRat p ((∑ e', v (.inl e') • e'.1) +
        ∑ a : ↥(extraGens S hS), v (.inr a) • a.1) =
        ∑ e', ((v (.inl e') : ℚ) +
          ∑ a : ↥(extraGens S hS), (v (.inr a) : ℚ) * q a e') • natToRat p e'.1 := by
      rw [map_add, map_sum, map_sum]
      have h1 : ∑ e' : ↥(mult S hS), natToRat p (v (.inl e') • e'.1) =
          ∑ e' : ↥(mult S hS), (v (.inl e') : ℚ) • natToRat p e'.1 :=
        Finset.sum_congr rfl fun e' _ ↦ by rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]
      have h2 : ∑ a : ↥(extraGens S hS), natToRat p (v (.inr a) • a.1) =
          ∑ e' : ↥(mult S hS), (∑ a : ↥(extraGens S hS), (v (.inr a) : ℚ) * q a e') •
            natToRat p e'.1 := by
        calc
          ∑ a, natToRat p (v (.inr a) • a.1)
              = ∑ a, ∑ e', ((v (.inr a) : ℚ) * q a e') • natToRat p e'.1 :=
                Finset.sum_congr rfl fun a _ ↦ by
                  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, hq_eq a, Finset.smul_sum]
                  exact Finset.sum_congr rfl fun e' _ ↦ by rw [smul_smul]
          _ = ∑ e', ∑ a, ((v (.inr a) : ℚ) * q a e') • natToRat p e'.1 := Finset.sum_comm
          _ = ∑ e', (∑ a, (v (.inr a) : ℚ) * q a e') • natToRat p e'.1 :=
              Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_smul).symm
      rw [h1, h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e' _ ↦ (add_smul _ _ _).symm
    rw [hlhs, hrhs] at hdeg_rat
    have hdiff : ∑ e', ((u (.inl e') : ℚ) -
        ((v (.inl e') : ℚ) + ∑ a : ↥(extraGens S hS), (v (.inr a) : ℚ) * q a e')) •
        natToRat p e'.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hdeg_rat
    have hcoeff := (Fintype.linearIndependent_iff.mp h_indep) _ hdiff e
    rw [hue0, Nat.cast_zero, zero_sub, neg_eq_zero] at hcoeff
    have hsum_nn : 0 ≤ ∑ a : ↥(extraGens S hS), (v (.inr a) : ℚ) * q a e :=
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (hq_nn a e)
    have hv0 : (v (.inl e) : ℚ) = 0 := by linarith [Nat.cast_nonneg (α := ℚ) (v (.inl e))]
    exact Nat.cast_eq_zero.mp hv0

private lemma y_only_shift_cases {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hstrong : IsStrong S) {v : GenIdx S hS →₀ ℕ} (hv_x : ∀ e : ↥(mult S hS), v (.inl e) = 0)
    (hv_ne0 : v ≠ 0) :
    (∃ a : ↥(extraGens S hS), v = Finsupp.single (.inr a) 1) ∨
    (∃ a : ↥(extraGens S hS), 2 • a.1 ∈ apSet S (multSet S) ∧ v = Finsupp.single (.inr a) 2) ∨
    ((∃ a₁ a₂ : ↥(extraGens S hS), a₁ ≠ a₂ ∧
        v = Finsupp.single (.inr a₁) 1 + Finsupp.single (.inr a₂) 1) ∨
      (∃ a : ↥(extraGens S hS), 2 • a.1 ∉ apSet S (multSet S) ∧
        v = Finsupp.single (.inr a) 2) ∨
      (∃ a : ↥(extraGens S hS), 2 • a.1 ∈ apSet S (multSet S) ∧
        v = Finsupp.single (.inr a) 3)) ∨
    (∃ (v_head v' : GenIdx S hS →₀ ℕ) (e : Fin p → ℕ) (a₀ : ↥(extraGens S hS)),
      v = v_head + v' ∧ e ∈ multSet S ∧
      leMonoid S e (Finsupp.linearCombination ℕ (genVec S hS) v_head) ∧
      1 ≤ v (.inr a₀) ∧ 1 ≤ v' (.inr a₀)) := by
  have hv_y : ∃ a : ↥(extraGens S hS), 1 ≤ v (.inr a) := by
    by_contra hno; push Not at hno
    exact hv_ne0 (by
      ext i; rcases i with e | a
      · simp [hv_x e]
      · have := hno a; simp only [Finsupp.coe_zero, Pi.zero_apply]; omega)
  by_cases htwo : ∃ a₁ a₂ : ↥(extraGens S hS), a₁ ≠ a₂ ∧ 1 ≤ v (.inr a₁) ∧ 1 ≤ v (.inr a₂)
  · obtain ⟨a₁, a₂, hne, h1, h2⟩ := htwo
    let v' := v - Finsupp.single (.inr a₁) 1 - Finsupp.single (.inr a₂) 1
    have hv_eq : v = (Finsupp.single (.inr a₁) 1 + Finsupp.single (.inr a₂) 1) + v' :=
      (finsupp_sub_two_singles_add v (Sum.inr_injective.ne hne) h1 h2).symm
    by_cases hv'0 : v' = 0
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨a₁, a₂, hne, by rw [hv_eq, hv'0, add_zero]⟩)))
    · obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hv'0
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hi₀
      have hi₀_y : ∃ a₀ : ↥(extraGens S hS), i₀ = .inr a₀ := by
        rcases i₀ with e₀ | a₀
        · exact (hi₀ (by simp [v', hv_x e₀])).elim
        · exact ⟨a₀, rfl⟩
      obtain ⟨a₀, rfl⟩ := hi₀_y
      have ha₁ := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a₁ : GenIdx S hS))
      have ha₂ := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a₂ : GenIdx S hS))
      rw [genVec_inr] at ha₁ ha₂
      obtain ⟨e, he_mult, hele⟩ := (isStrong_iff.mp hstrong) a₁.1 ha₁.1 ha₁.2.1
        a₂.1 ha₂.1 ha₂.2.1 (fun h ↦ hne (Subtype.ext h))
      have ha₀_v' : 1 ≤ v' (.inr a₀) := Nat.pos_of_ne_zero hi₀
      have ha₀_v : 1 ≤ v (.inr a₀) := by
        rw [hv_eq]; simp only [Finsupp.coe_add, Pi.add_apply]; omega
      exact Or.inr (Or.inr (Or.inr ⟨_, v', e, a₀, hv_eq, he_mult, by simpa using hele,
        ha₀_v, ha₀_v'⟩))
  · push Not at htwo
    obtain ⟨a, ha_pos⟩ := hv_y
    have ha_only : ∀ a' : ↥(extraGens S hS), a' ≠ a → v (.inr a') = 0 := fun a' ha' ↦ by
      by_contra h0; exact absurd (Nat.pos_of_ne_zero h0) (not_le.mpr (htwo a a' ha'.symm ha_pos))
    have hv_single : v = Finsupp.single (.inr a) (v (.inr a)) := by
      ext i; rcases i with e | a'
      · simp [hv_x e]
      · by_cases h : a' = a <;> simp [ha_only, h]
    by_cases hv1 : v (.inr a) = 1
    · exact Or.inl ⟨a, by rwa [hv1] at hv_single⟩
    · by_cases hap : 2 • a.1 ∈ apSet S (multSet S)
      · by_cases hv2 : v (.inr a) = 2
        · exact Or.inr (Or.inl ⟨a, hap, by rwa [hv2] at hv_single⟩)
        · by_cases hv3 : v (.inr a) = 3
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨a, hap, by rwa [hv3] at hv_single⟩))))
          · obtain ⟨e, he_mult, hele⟩ := exists_mult_le_three_nsmul (hS := hS) hstrong a
            have hv_ge4 : 4 ≤ v (.inr a) := by omega
            have hv_eq : v = Finsupp.single (.inr a) 3 + (v - Finsupp.single (.inr a) 3) := by
              rw [add_comm]; exact (finsupp_sub_single_add v (.inr a) 3 (by omega)).symm
            exact Or.inr (Or.inr (Or.inr ⟨_, _, e, a, hv_eq, he_mult, by simpa using hele,
              ha_pos, by simp; omega⟩))
      · by_cases hv2 : v (.inr a) = 2
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨a, hap, by rwa [hv2] at hv_single⟩))))
        · have ha := mem_msgSet_iff.mp (genVec_mem_msgSet (.inr a : GenIdx S hS))
          rw [genVec_inr] at ha
          have hap' := hap; rw [mem_apSet_iff] at hap'; push Not at hap'
          obtain ⟨e, he_mult, hele⟩ := hap' (S.nsmul_mem ha.1 2)
          have hv_ge3 : 3 ≤ v (.inr a) := by omega
          have hv_eq : v = Finsupp.single (.inr a) 2 + (v - Finsupp.single (.inr a) 2) := by
            rw [add_comm]; exact (finsupp_sub_single_add v (.inr a) 2 (by omega)).symm
          exact Or.inr (Or.inr (Or.inr ⟨_, _, e, a, hv_eq, he_mult, by simpa using hele,
            ha_pos, by simp; omega⟩))

private lemma indisp_x_deg_mem {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hsimp : IsSimplicialStrongWithCardMult S hS) (hstrong : IsStrong S) {k : Type*} [Field k]
    {u : GenIdx S hS →₀ ℕ} (hu_no_y : ∀ a : ↥(extraGens S hS), u (.inr a) = 0)
    (hind : ToricIdeal.IsIndispensableMonomial k (genVec S hS) u) :
    (∃ a₁ ∈ extraGensSet S, ∃ a₂ ∈ extraGensSet S, a₁ ≠ a₂ ∧
      Finsupp.linearCombination ℕ (genVec S hS) u = a₁ + a₂) ∨
    (∃ a ∈ extraGensSet S, 2 • a ∉ apSet S (multSet S) ∧
      Finsupp.linearCombination ℕ (genVec S hS) u = 2 • a) ∨
    (∃ a ∈ extraGensSet S, 2 • a ∈ apSet S (multSet S) ∧
      Finsupp.linearCombination ℕ (genVec S hS) u = 3 • a) := by
  obtain ⟨hcard, _⟩ := (ToricIdeal.isIndispensableMonomial_iff (coordSumHom p)
    (coordSumHom_genVec_pos S hS) u).mp hind
  have hlt : 1 < (ToricIdeal.fiber (genVec S hS)
      (Finsupp.linearCombination ℕ (genVec S hS) u)).ncard := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := (Set.one_lt_ncard (fiber_genVec_finite S hS _)).mp hlt
  obtain ⟨v, hv, hvu⟩ : ∃ v ∈ ToricIdeal.fiber (genVec S hS)
      (Finsupp.linearCombination ℕ (genVec S hS) u), v ≠ u :=
    if hv₁u : v₁ = u then ⟨v₂, hv₂, fun h ↦ hv₁₂ (hv₁u.trans h.symm)⟩ else ⟨v₁, hv₁, hv₁u⟩
  have hv_x : ∀ e : ↥(mult S hS), v (.inl e) = 0 :=
    v_inl_eq_zero_of_indisp_x hS hsimp hu_no_y hind hv hvu
  have hv_ne0 : v ≠ 0 := by
    rintro rfl
    have h0 := ToricIdeal.mem_fiber_iff.mp hv; rw [map_zero] at h0
    exact hvu ((ToricIdeal.linearCombination_eq_zero_iff_of_pos_grading
      (coordSumHom p) (coordSumHom_genVec_pos S hS)).mp h0.symm).symm
  rcases y_only_shift_cases hS hstrong hv_x hv_ne0 with
    ⟨a, rfl⟩ | ⟨a, hap, rfl⟩ | (⟨a₁, a₂, hne, rfl⟩ | ⟨a, hnap, rfl⟩ | ⟨a, hap, rfl⟩) |
    ⟨v_head, v', e, a₀, hv_eq, he, hle, _, ha₀_v'⟩
  · have hu_mem : u ∈ ToricIdeal.fiber (genVec S hS) (genVec S hS (.inr a)) := by
      rw [ToricIdeal.mem_fiber_iff, ← ToricIdeal.mem_fiber_iff.mp hv,
        Finsupp.linearCombination_single, one_smul]
    rw [fiber_msg_eq_singleton hS (.inr a), Set.mem_singleton_iff] at hu_mem
    exact (hvu hu_mem.symm).elim
  · have hm_eq : Finsupp.linearCombination ℕ (genVec S hS) u = 2 • a.1 := by
      rw [← ToricIdeal.mem_fiber_iff.mp hv, Finsupp.linearCombination_single, genVec_inr]
    have h1 := fiber_ncard_eq_one_of_mem_apSet hS hstrong hap
    rw [← hm_eq] at h1; omega
  · refine Or.inl ⟨a₁.1, (mem_extraGens_iff hS).mp a₁.2, a₂.1, (mem_extraGens_iff hS).mp a₂.2,
      fun h ↦ hne (Subtype.ext h), ?_⟩
    rw [← ToricIdeal.mem_fiber_iff.mp hv]; simp
  · refine Or.inr (Or.inl ⟨a.1, (mem_extraGens_iff hS).mp a.2, hnap, ?_⟩)
    rw [← ToricIdeal.mem_fiber_iff.mp hv]; simp
  · refine Or.inr (Or.inr ⟨a.1, (mem_extraGens_iff hS).mp a.2, hap, ?_⟩)
    rw [← ToricIdeal.mem_fiber_iff.mp hv]; simp
  · obtain ⟨e', w₀, _, hw⟩ := exists_fiber_shift_of_leMonoid hS (u_tail := v') he hle
    rw [← hv_eq, ToricIdeal.mem_fiber_iff.mp hv] at hw
    have hw_eq_u : Finsupp.single (.inl e') 1 + w₀ + v' = u := by
      by_contra hwu
      have h0 := v_inl_eq_zero_of_indisp_x hS hsimp hu_no_y hind hw hwu e'
      simp at h0
    have hwi := congrArg (fun x : GenIdx S hS →₀ ℕ ↦ x (.inr a₀)) hw_eq_u
    simp only [Finsupp.coe_add, Pi.add_apply, hu_no_y a₀] at hwi; omega

/-- Lemma `\ref{IndispSimplicial}`: for a simplicial strong affine semigroup `S` with
`|Mult(S)| = p`, the set of $S$-degrees of all indispensable monomials of `I_S` equals the union of
the five explicit degree sets from `TheoremYiYj`. -/
theorem indispensable_degrees_simplicial {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hsimp : IsSimplicialStrongWithCardMult S hS) (hstrong : IsStrong S)
    (k : Type*) [Field k] :
    {Finsupp.linearCombination ℕ (genVec S hS) u |
        (u : GenIdx S hS →₀ ℕ) (_ : ToricIdeal.IsIndispensableMonomial k (genVec S hS) u)} =
      {m : Fin p → ℕ | ∃ a₁ ∈ extraGensSet S, ∃ a₂ ∈ extraGensSet S,
        a₁ ≠ a₂ ∧ m = a₁ + a₂} ∪
      {m : Fin p → ℕ | ∃ a ∈ extraGensSet S, 2 • a ∉ apSet S (multSet S) ∧ m = 2 • a} ∪
      {m : Fin p → ℕ | ∃ a ∈ extraGensSet S, 2 • a ∈ apSet S (multSet S) ∧ m = 3 • a} ∪
      {m : Fin p → ℕ | ∃ a : ↥(extraGens S hS), ∃ ω ∈ minPosetBasis (tSet S hS a),
        m = (∑ e : ↥(mult S hS), ω e • e.1) + a.1} ∪
      {m : Fin p → ℕ | ∃ a : ↥(extraGens S hS), ∃ ω ∈ minPosetBasis (tPrimeSet S hS a),
        2 • a.1 ∈ apSet S (multSet S) ∧
        m = (∑ e : ↥(mult S hS), ω e • e.1) + 2 • a.1} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨u, hind, rfl⟩
    by_cases hy : ∃ a : ↥(extraGens S hS), 1 ≤ u (.inr a)
    · rcases (isIndispensableMonomial_y_iff hS hstrong hy).mp hind with
        ⟨a₁, a₂, hne, rfl⟩ | ⟨a, hnap, rfl⟩ | ⟨a, hap, rfl⟩ |
        ⟨a, ω, hω, rfl⟩ | ⟨a, ω, hω, hap, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨a₁.1, (mem_extraGens_iff hS).mp a₁.2,
          a₂.1, (mem_extraGens_iff hS).mp a₂.2, fun h ↦ hne (Subtype.ext h), by simp⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a.1, (mem_extraGens_iff hS).mp a.2, hnap, by simp⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨a.1, (mem_extraGens_iff hS).mp a.2, hap, by simp⟩))
      · exact Or.inl (Or.inr ⟨a, ω, hω, by simp⟩)
      · exact Or.inr ⟨a, ω, hω, hap, by simp⟩
    · push Not at hy
      rcases indisp_x_deg_mem hS hsimp hstrong (fun a ↦ by have := hy a; omega) hind with
        h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
      · exact Or.inl (Or.inl (Or.inr h3))
  · rintro ((((⟨a₁, ha₁, a₂, ha₂, hne, rfl⟩ | ⟨a, ha, hnap, rfl⟩) | ⟨a, ha, hap, rfl⟩) |
      ⟨a, ω, hω, rfl⟩) | ⟨a, ω, hω, _, rfl⟩)
    · refine ⟨Finsupp.single (.inr ⟨a₁, (mem_extraGens_iff hS).mpr ha₁⟩) 1 +
          Finsupp.single (.inr ⟨a₂, (mem_extraGens_iff hS).mpr ha₂⟩) 1,
        indisp_of_y_pair hS hstrong (fun h ↦ hne (congrArg Subtype.val h)), by simp⟩
    · refine ⟨Finsupp.single (.inr ⟨a, (mem_extraGens_iff hS).mpr ha⟩) 2,
        indisp_of_y_sq hS (by simpa using hnap), by simp⟩
    · refine ⟨Finsupp.single (.inr ⟨a, (mem_extraGens_iff hS).mpr ha⟩) 3,
        indisp_of_y_cube hS hstrong (by simpa using hap), by simp⟩
    · exact ⟨(∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) + Finsupp.single (.inr a) 1,
        indisp_of_x_y_pow hS a 1 le_rfl (tSet S hS a) (fun α ↦ by simp [mem_tSet_iff]) hω, by simp⟩
    · exact ⟨(∑ e : ↥(mult S hS), Finsupp.single (.inl e) (ω e)) + Finsupp.single (.inr a) 2,
        indisp_of_x_y_pow hS a 2 (by norm_num) (tPrimeSet S hS a)
          (fun α ↦ by simp [mem_tPrimeSet_iff]) hω, by simp⟩

private lemma reachable_of_exists_inl {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hsimp : IsSimplicialStrongWithCardMult S hS) {k : Type*} [Field k]
    (hCM : TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S)) {m : Fin p → ℕ}
    {u v : ToricIdeal.fiber (genVec S hS) m}
    (hu : ∃ e₁ : ↥(mult S hS), 1 ≤ u.1 (.inl e₁))
    (hv : ∃ e₂ : ↥(mult S hS), 1 ≤ v.1 (.inl e₂)) :
    (ToricIdeal.fiberComplex (genVec S hS) m).oneSkeleton.Reachable u v := by
  obtain ⟨e₁, he₁⟩ := hu; obtain ⟨e₂, he₂⟩ := hv
  by_cases he12 : e₁ = e₂
  · subst he12
    by_cases huv : u = v
    · rw [huv]
    · exact SimpleGraph.Adj.reachable (ToricIdeal.fiberComplex_oneSkeleton_adj_iff_exists.mpr
        ⟨Subtype.coe_ne_coe.mpr huv, .inl e₁, he₁, he₂⟩)
  · obtain ⟨hcard, h_indep, h_span⟩ := isSimplicialStrongWithCardMult_iff.mp hsimp
    let eEquiv : Fin p ≃ ↥(mult S hS) := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
    let eFun : Fin p → S := fun i ↦
      ⟨(eEquiv i).1, multSet_subset S ((mem_mult_iff hS).mp (eEquiv i).2)⟩
    have h_indep' : LinearIndependent ℚ (fun i (j : Fin p) ↦ ((eFun i : Fin p → ℕ) j : ℚ)) :=
      (show (fun i (j : Fin p) ↦ ((eFun i : Fin p → ℕ) j : ℚ)) =
        (fun e : ↥(mult S hS) ↦ natToRat p e.1) ∘ eEquiv from by ext i j; simp [eFun]) ▸
      h_indep.comp eEquiv eEquiv.injective
    have h_span' : ∀ s : S, ∃ N : ℕ, 0 < N ∧ N • s ∈ AddSubmonoid.closure (Set.range eFun) := by
      intro s; obtain ⟨N, hN, hNs⟩ := h_span s.1 s.2; refine ⟨N, hN, ?_⟩
      have hsub : AddSubmonoid.closure (multSet S) ≤
          (AddSubmonoid.closure (Set.range eFun)).map S.subtype := by
        rw [AddSubmonoid.closure_le]; intro x hx; rw [AddMonoidHom.map_mclosure]
        exact AddSubmonoid.subset_closure ⟨eFun (eEquiv.symm ⟨x, (mem_mult_iff hS).mpr hx⟩),
          Set.mem_range_self _, by simp [eFun]⟩
      obtain ⟨y, hy, hyx⟩ := hsub hNs
      exact (S.subtype_injective (hyx.trans (map_nsmul S.subtype N s).symm)) ▸ hy
    let u₁ := u.1 - Finsupp.single (.inl e₁) 1
    let v₂ := v.1 - Finsupp.single (.inl e₂) 1
    have hs₁_sum : Finsupp.linearCombination ℕ (genVec S hS) u₁ + e₁.1 = m := by
      have h := congrArg (Finsupp.linearCombination ℕ (genVec S hS))
        (finsupp_sub_single_add u.1 (.inl e₁) 1 he₁)
      rwa [map_add, Finsupp.linearCombination_single, one_smul, genVec_inl,
        ToricIdeal.mem_fiber_iff.mp u.2] at h
    have hs₂_sum : Finsupp.linearCombination ℕ (genVec S hS) v₂ + e₂.1 = m := by
      have h := congrArg (Finsupp.linearCombination ℕ (genVec S hS))
        (finsupp_sub_single_add v.1 (.inl e₂) 1 he₂)
      rwa [map_add, Finsupp.linearCombination_single, one_smul, genVec_inl,
        ToricIdeal.mem_fiber_iff.mp v.2] at h
    let z : Fin p → ℤ :=
      AffineAddMonoid.castIntHom p m -
        AffineAddMonoid.castIntHom p e₁.1 - AffineAddMonoid.castIntHom p e₂.1
    have hz_cl : z ∈ AddSubgroup.closure
        (AffineAddMonoid.castIntHom p '' (S : Set (Fin p → ℕ))) := by
      have hmS : m ∈ S := ToricIdeal.mem_fiber_iff.mp u.2 ▸ linearCombination_genVec_mem u.1
      exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (AddSubgroup.subset_closure ⟨m, hmS, rfl⟩)
        (AddSubgroup.subset_closure ⟨e₁.1, multSet_subset S ((mem_mult_iff hS).mp e₁.2), rfl⟩))
        (AddSubgroup.subset_closure ⟨e₂.1, multSet_subset S ((mem_mult_iff hS).mp e₂.2), rfl⟩)
    have hzi : z + AffineAddMonoid.castIntHom p (eFun (eEquiv.symm e₁)).1 ∈
        AffineAddMonoid.castIntHom p '' (S : Set (Fin p → ℕ)) := by
      refine ⟨_, linearCombination_genVec_mem v₂, ?_⟩
      ext idx; have hsum := congrFun hs₂_sum idx
      simp only [z, eFun, Equiv.apply_symm_apply, Pi.add_apply, Pi.sub_apply,
        AffineAddMonoid.castIntHom_apply] at hsum ⊢; omega
    have hzj : z + AffineAddMonoid.castIntHom p (eFun (eEquiv.symm e₂)).1 ∈
        AffineAddMonoid.castIntHom p '' (S : Set (Fin p → ℕ)) := by
      refine ⟨_, linearCombination_genVec_mem u₁, ?_⟩
      ext idx; have hsum := congrFun hs₁_sum idx
      simp only [z, eFun, Equiv.apply_symm_apply, Pi.add_apply, Pi.sub_apply,
        AffineAddMonoid.castIntHom_apply] at hsum ⊢; omega
    obtain ⟨s, hsS, hsz⟩ := AddMonoidAlgebra.mem_of_mem_add_of_isCohenMacaulay
      S hS eFun h_indep' h_span' hCM (fun h ↦ he12 (eEquiv.symm.injective h)) z hz_cl hzi hzj
    have hsum_m : e₁.1 + e₂.1 + s = m := by
      ext idx; have hidx := congrFun hsz idx
      rw [AffineAddMonoid.castIntHom_apply] at hidx
      change (s idx : ℤ) = (m idx : ℤ) - (e₁.1 idx : ℤ) - (e₂.1 idx : ℤ) at hidx
      simp only [Pi.add_apply]; omega
    obtain ⟨w₀, hw₀⟩ := exists_mem_fiber_of_mem hS hsS
    let w : ToricIdeal.fiber (genVec S hS) m :=
      ⟨Finsupp.single (.inl e₁) 1 + Finsupp.single (.inl e₂) 1 + w₀, by
        rw [ToricIdeal.mem_fiber_iff, map_add, map_add, Finsupp.linearCombination_single,
          Finsupp.linearCombination_single, one_smul, one_smul, genVec_inl, genVec_inl,
          ToricIdeal.mem_fiber_iff.mp hw₀, hsum_m]⟩
    have hruw : (ToricIdeal.fiberComplex (genVec S hS) m).oneSkeleton.Reachable u w :=
      if huw : u = w then by rw [huw]
      else SimpleGraph.Adj.reachable (ToricIdeal.fiberComplex_oneSkeleton_adj_iff_exists.mpr
        ⟨Subtype.coe_ne_coe.mpr huw, .inl e₁, he₁, by
          dsimp only [w]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega⟩)
    have hrwv : (ToricIdeal.fiberComplex (genVec S hS) m).oneSkeleton.Reachable w v :=
      if hwv : w = v then by rw [hwv]
      else SimpleGraph.Adj.reachable (ToricIdeal.fiberComplex_oneSkeleton_adj_iff_exists.mpr
        ⟨Subtype.coe_ne_coe.mpr hwv, .inl e₂, by
          dsimp only [w]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega,
          he₂⟩)
    exact hruw.trans hrwv

/-- Proposition `\ref{CM_simplicial_strong}`: for a Cohen–Macaulay simplicial strong affine
semigroup `S ≤ Fin p → ℕ` with `|Mult(S)| = p`, the set of Betti degrees of `I_S` is
$\{a_1 + a_2 \mid a_1, a_2 \in A, a_1 \neq a_2\} \cup
\{2a \mid 2a \in 2A \setminus \mathrm{Ap}(S, E)\} \cup
\{3a \mid 2a \in 2A \cap \mathrm{Ap}(S, E)\}$. -/
theorem bettiDegrees_of_cohenMacaulay_simplicial_strong {p : ℕ}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    (hsimp : IsSimplicialStrongWithCardMult S hS) (hstrong : IsStrong S)
    {k : Type*} [Field k] (hCM : TauCeti.Ring.IsCohenMacaulay (AddMonoidAlgebra k S)) :
    {m : Fin p → ℕ | ToricIdeal.IsBettiDegree (genVec S hS) m} =
      {m : Fin p → ℕ | ∃ a₁ ∈ extraGensSet S, ∃ a₂ ∈ extraGensSet S,
        a₁ ≠ a₂ ∧ m = a₁ + a₂} ∪
      {m : Fin p → ℕ | ∃ a ∈ extraGensSet S, 2 • a ∉ apSet S (multSet S) ∧ m = 2 • a} ∪
      {m : Fin p → ℕ | ∃ a ∈ extraGensSet S, 2 • a ∈ apSet S (multSet S) ∧ m = 3 • a} := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro hbetti
    by_contra hnot; push Not at hnot
    rcases hnot with ⟨⟨hnot1, hnot2⟩, hnot3⟩
    obtain ⟨hm0, hne, hnconn⟩ := ToricIdeal.isBettiDegree_iff.mp hbetti
    have h_to_x : ∀ v : ToricIdeal.fiber (genVec S hS) m,
        ∃ w : ToricIdeal.fiber (genVec S hS) m,
          (∃ e : ↥(mult S hS), 1 ≤ w.1 (.inl e)) ∧
          (ToricIdeal.fiberComplex (genVec S hS) m).oneSkeleton.Reachable v w := by
      intro v
      by_cases hv_x : ∃ e : ↥(mult S hS), 1 ≤ v.1 (.inl e)
      · exact ⟨v, hv_x, SimpleGraph.Reachable.refl v⟩
      · push Not at hv_x
        have hv_x0 : ∀ e : ↥(mult S hS), v.1 (.inl e) = 0 := fun e ↦ by have := hv_x e; omega
        have hv0 : v.1 ≠ 0 := fun h0 ↦
          hm0 (by simpa [h0] using (ToricIdeal.mem_fiber_iff.mp v.2).symm)
        rcases y_only_shift_cases hS hstrong hv_x0 hv0 with
          ⟨a, hva⟩ | ⟨a, hap, hva⟩ |
          (⟨a₁, a₂, hne_a, hva⟩ | ⟨a, hnap, hva⟩ | ⟨a, hap, hva⟩) |
          ⟨v_head, v', e, a₀, hv_eq, he, hle, ha₀_v, ha₀_v'⟩
        · have hsing := fiber_msg_eq_singleton hS (.inr a)
          have hm_eq : m = genVec S hS (.inr a) := by
            rw [← ToricIdeal.mem_fiber_iff.mp v.2, hva, Finsupp.linearCombination_single, one_smul]
          exact (not_isBettiDegree_of_fiber_eq_singleton (hm_eq ▸ hsing) hbetti).elim
        · have hm_eq : m = 2 • a.1 := by
            rw [← ToricIdeal.mem_fiber_iff.mp v.2, hva,
              Finsupp.linearCombination_single, genVec_inr]
          exact (not_isBettiDegree_of_mem_apSet hS hstrong (hm_eq ▸ hap) hbetti).elim
        · exact (hnot1 a₁.1 ((mem_extraGens_iff hS).mp a₁.2) a₂.1
            ((mem_extraGens_iff hS).mp a₂.2) (fun h ↦ hne_a (Subtype.ext h))
            (by rw [← ToricIdeal.mem_fiber_iff.mp v.2, hva]; simp)).elim
        · exact (hnot2 a.1 ((mem_extraGens_iff hS).mp a.2) hnap
            (by rw [← ToricIdeal.mem_fiber_iff.mp v.2, hva]; simp)).elim
        · exact (hnot3 a.1 ((mem_extraGens_iff hS).mp a.2) hap
            (by rw [← ToricIdeal.mem_fiber_iff.mp v.2, hva]; simp)).elim
        · obtain ⟨e', w₀, _, hw⟩ := exists_fiber_shift_of_leMonoid hS (u_tail := v') he hle
          rw [← hv_eq, ToricIdeal.mem_fiber_iff.mp v.2] at hw
          let w : ToricIdeal.fiber (genVec S hS) m := ⟨Finsupp.single (.inl e') 1 + w₀ + v', hw⟩
          have hw_ne_v : w.1 ≠ v.1 := fun heq ↦ by
            have h1e := congrArg (fun x : GenIdx S hS →₀ ℕ ↦ x (.inl e')) heq
            dsimp only [w] at h1e
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hv_x0 e'] at h1e
            omega
          have hwe : 1 ≤ w.1 (.inl e') := by
            dsimp only [w]; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
          have hwa₀ : 1 ≤ w.1 (.inr a₀) := by
            dsimp only [w]; simp only [Finsupp.coe_add, Pi.add_apply]; omega
          exact ⟨w, ⟨e', hwe⟩, SimpleGraph.Adj.reachable
            (ToricIdeal.fiberComplex_oneSkeleton_adj_iff_exists.mpr
              ⟨hw_ne_v.symm, .inr a₀, ha₀_v, hwa₀⟩)⟩
    apply hnconn
    refine { preconnected := fun v₁ v₂ ↦ ?_, nonempty := hne.to_subtype }
    obtain ⟨w₁, hw₁_x, hr₁⟩ := h_to_x v₁
    obtain ⟨w₂, hw₂_x, hr₂⟩ := h_to_x v₂
    exact (hr₁.trans (reachable_of_exists_inl hS hsimp hCM hw₁_x hw₂_x)).trans hr₂.symm
  · rintro ((⟨a₁, ha₁, a₂, ha₂, hne, rfl⟩ | ⟨a, ha, hnap, rfl⟩) | ⟨a, ha, hap, rfl⟩)
    · have hind := indisp_of_y_pair (k := k) hS hstrong (a₁ := ⟨a₁, (mem_extraGens_iff hS).mpr ha₁⟩)
        (a₂ := ⟨a₂, (mem_extraGens_iff hS).mpr ha₂⟩) (fun h ↦ hne (congrArg Subtype.val h))
      simpa using ((ToricIdeal.isIndispensableMonomial_iff_isolated_component (coordSumHom p)
        (coordSumHom_genVec_pos S hS) _).mp hind).1
    · have hind := indisp_of_y_sq (k := k) hS (a := ⟨a, (mem_extraGens_iff hS).mpr ha⟩)
        (by simpa using hnap)
      simpa using ((ToricIdeal.isIndispensableMonomial_iff_isolated_component (coordSumHom p)
        (coordSumHom_genVec_pos S hS) _).mp hind).1
    · have hind := indisp_of_y_cube (k := k) hS hstrong (a := ⟨a, (mem_extraGens_iff hS).mpr ha⟩)
        (by simpa using hap)
      simpa using ((ToricIdeal.isIndispensableMonomial_iff_isolated_component (coordSumHom p)
        (coordSumHom_genVec_pos S hS) _).mp hind).1

end SimplicialAndCM

end Papers.arxiv_2606_28420
