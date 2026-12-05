module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiming Ding, Wolfgang Steiner, Yun Sun,
   "Open dynamical systems in topologically expansive decreasing Lorenz maps", arXiv:2610.03327,
   https://arxiv.org/abs/2610.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_03327/README.md.
-/

public import Papers.arxiv_2610_03327.TwoHoles
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Dynamics.TopologicalEntropy.Semiconj

/-!
# Entropy Bifurcation Sets, Self-Survival Characterization, and Lebesgue Nullity

This module establishes, in Lean with standard axioms, the topological-entropy right-boundary
bifurcation sets in both symbolic and geometric coordinates, the self-survival characterization of
geometric right-boundary bifurcation parameters, the parameter-transfer inclusion and pullback-null
criterion for topologically expansive decreasing Lorenz maps, and the Lebesgue nullity of
negative-doubling survivor sets and bifurcation sets:

1. **Survivor-set monotonicity and entropy invariance**: `survivorSet_anti_right` and
   `survivorSet_mono_left` establish inclusion monotonicity of $S_f(a, b)$ across critical-endpoint
   completions, and `IsDecreasingLorenzMap.survivorEntropy_eq_of_survivorSet_eq` proves that
   equality of survivor sets implies equality of survivor topological entropies.
2. **Symbolic and geometric entropy bifurcation sets**: `symEntropyBifurcationSet` ($B(\mathbf{a})$)
   and `geomEntropyBifurcationSet` ($B_f(a)$) satisfy $B(\mathbf{a}) \subseteq E(\mathbf{a})$ and
   $B_f(a) \subseteq E_f(a)$, and outside these sets the topological entropy is locally constant
   relative to the parameter domain.
3. **Self-survival characterization and pullback-null transfer**: for every decreasing Lorenz map
   with $a \le c$, $E_f(a) = \{b \in [c, 1) \mid b \in S_f(a, b)\}$; for $f \in \mathrm{EDLM}$ and
   $a \in (0, c]$, $E_f(a) \subseteq C(f) \cup \Phi_f^{-1}(E_{-2}(m))$, so `PullbackNullCondition`
   implies that both $E_f(a)$ and $B_f(a)$ have Lebesgue measure zero.
4. **Measure preservation and Lebesgue nullity for $T_{-2}$**: `negDoublingMap` preserves restricted
   Lebesgue measure on $[0, 1]$, every hole $(a, d)$ with $a \le 1 / 2 < d$ has Lebesgue-null
   survivor set $S_{-2}(a, d)$, and consequently both $E(a)$ and $B(a)$ are Lebesgue null for every
   $a \le 1 / 2$.

## Main declarations

* `Papers.arxiv_2610_03327.symEntropyBifurcationSet`,
  `Papers.arxiv_2610_03327.geomEntropyBifurcationSet`,
  `Papers.arxiv_2610_03327.negDoublingEntropyBifurcationSet`: symbolic and geometric
  right-boundary entropy bifurcation sets $B(\mathbf{a})$, $B_f(a)$, and $B(a)$.
* `Papers.arxiv_2610_03327.IsDecreasingLorenzMap.survivorEntropy_eq_of_survivorSet_eq`,
  `IsDecreasingLorenzMap.geomEntropyBifurcationSet_subset_geomBifurcationSet`,
  `exists_survivorEntropy_eq_of_notMem_geomEntropyBifurcationSet`: entropy invariance under
  survivor-set equality, $B_f(a) \subseteq E_f(a)$, and local constancy outside $B_f(a)$.
* `Papers.arxiv_2610_03327.IsDecreasingLorenzMap.geomBifurcationSet_eq_self_survivorSet`,
  `IsExpansiveDecreasingLorenzMap.geomBifurcationSet_subset_precritical_union_preimage`,
  `PullbackNullCondition`,
  `IsExpansiveDecreasingLorenzMap.volume_geomBifurcationSet_eq_zero_of_pullbackNull`,
  `IsExpansiveDecreasingLorenzMap.volume_geomEntropyBifurcationSet_eq_zero_of_pullbackNull`:
  geometric self-survival characterization, parameter-transfer inclusion, and pullback-null
  Lebesgue measure zero theorems.
* `Papers.arxiv_2610_03327.measurePreserving_negDoublingMap`,
  `volume_survivorSet_negDoublingMap_eq_zero`,
  `volume_negDoublingBifurcationSet_eq_zero`,
  `volume_negDoublingEntropyBifurcationSet_eq_zero`: restricted Lebesgue measure preservation for
  $T_{-2}$ and Lebesgue nullity of $S_{-2}(a, d)$, $E(a)$, and $B(a)$.

## Source correspondence

* `revised.tex` (`arXiv:2610.03327`):
  - Section 4.4 (`B(\mathbf{a})`, and `B(a) \subseteq E(a)` in the staircase
    proof): `symEntropyBifurcationSet`, `geomEntropyBifurcationSet`,
    `negDoublingEntropyBifurcationSet`, `measurePreserving_negDoublingMap`,
    `volume_survivorSet_negDoublingMap_eq_zero`, `volume_negDoublingBifurcationSet_eq_zero`,
    `volume_negDoublingEntropyBifurcationSet_eq_zero`.
  - Section 5 (`\label{prop:edlm-null}` and `B_f(a) \subseteq E_f(a)`):
    `IsDecreasingLorenzMap.survivorEntropy_eq_of_survivorSet_eq`,
    `IsDecreasingLorenzMap.geomEntropyBifurcationSet_subset_geomBifurcationSet`,
    `IsDecreasingLorenzMap.geomBifurcationSet_eq_self_survivorSet`,
    `IsExpansiveDecreasingLorenzMap.geomBifurcationSet_subset_precritical_union_preimage`,
    `PullbackNullCondition`,
    `IsExpansiveDecreasingLorenzMap.volume_geomBifurcationSet_eq_zero_of_pullbackNull`,
    `IsExpansiveDecreasingLorenzMap.volume_geomEntropyBifurcationSet_eq_zero_of_pullbackNull`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03327

open Filter Function MeasureTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology

/-! ### 1. Survivor-set monotonicity and entropy invariance -/

private theorem completedMap_eq_of_gt {f : ℝ → ℝ} {c a v₁ v₂ : ℝ}
    (hv₁ : c < v₁) (hv₂ : c < v₂) :
    completedMap f c a v₁ = completedMap f c a v₂ := by
  ext x
  rw [completedMap_def, completedMap_def]
  by_cases hac : a = c
  · rw [ite_eq_left ⟨hac, hv₁⟩, ite_eq_left ⟨hac, hv₂⟩]
  · rw [ite_eq_right (fun h ↦ hac h.1), ite_eq_right (fun h ↦ hv₁.ne h.2),
      ite_eq_right (fun h ↦ hac h.1), ite_eq_right (fun h ↦ hv₂.ne h.2)]

private theorem completedMap_eq_of_lt {f : ℝ → ℝ} {c u₁ u₂ b : ℝ}
    (hu₁ : u₁ < c) (hu₂ : u₂ < c) :
    completedMap f c u₁ b = completedMap f c u₂ b := by
  ext x
  simp only [completedMap_def, hu₁.ne, hu₂.ne, hu₁, hu₂, false_and, true_and, ↓reduceIte]

/-- Whenever the first $k$ iterates of $f$ at $x$ avoid the critical point $c$, the $k$-th iterate
of `completedMap f c a b` at $x$ coincides with $f^k(x)$. -/
theorem iterate_completedMap_eq_of_forall_ne {f : ℝ → ℝ} {c : ℝ} (a b x : ℝ) {k : ℕ}
    (hne : ∀ j < k, f^[j] x ≠ c) :
    (completedMap f c a b)^[k] x = f^[k] x := by
  have haux : ∀ j ≤ k, (completedMap f c a b)^[j] x = f^[j] x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hjk : j < k := Nat.lt_of_succ_le hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hjk.le,
        completedMap_of_ne f (hne j hjk)]
  exact haux k le_rfl

private theorem iterate_completedMap_eq_of_forall_ne_c {f : ℝ → ℝ} {c : ℝ}
    (a₁ b₁ a₂ b₂ x : ℝ) {k : ℕ} (hne : ∀ j < k, (completedMap f c a₁ b₁)^[j] x ≠ c) :
    (completedMap f c a₂ b₂)^[k] x = (completedMap f c a₁ b₁)^[k] x := by
  have haux : ∀ j ≤ k, (completedMap f c a₂ b₂)^[j] x = (completedMap f c a₁ b₁)^[j] x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hjk : j < k := Nat.lt_of_succ_le hj
      have hj_ne := hne j hjk
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hjk.le,
        completedMap_of_ne f hj_ne, completedMap_of_ne f hj_ne]
  exact haux k le_rfl

/-- Right-endpoint antitonicity of survivor sets: whenever $c \le b_1 \le b_2$, enlarging the right
hole endpoint shrinks the survivor set ($S_f(a, b_2) \subseteq S_f(a, b_1)$), including at
critical-endpoint and empty holes. -/
theorem survivorSet_anti_right (f : ℝ → ℝ) {c a b₁ b₂ : ℝ}
    (hcb₁ : c ≤ b₁) (hb₁₂ : b₁ ≤ b₂) :
    survivorSet f c a b₂ ⊆ survivorSet f c a b₁ := by
  by_cases hab₁ : a < b₁
  · have hab₂ : a < b₂ := hab₁.trans_le hb₁₂
    rcases hb₁₂.eq_or_lt with rfl | hlt₁₂
    · exact Subset.rfl
    · rw [survivorSet_def, ite_eq_left hab₂, survivorSet_def, ite_eq_left hab₁]
      rintro x ⟨hxIcc, hx_surv⟩
      rcases hcb₁.eq_or_lt with hcb_eq | hcb₁_lt
      · subst b₁
        have hne : ∀ n : ℕ, (completedMap f c a b₂)^[n] x ≠ c := fun n h ↦
          hx_surv n (by rw [h]; exact ⟨hab₁, hlt₁₂⟩)
        refine ⟨hxIcc, fun n ↦ ?_⟩
        rw [iterate_completedMap_eq_of_forall_ne_c a b₂ a c x (fun j _ ↦ hne j)]
        exact fun h ↦ hx_surv n (Ioo_subset_Ioo_right hb₁₂ h)
      · rw [completedMap_eq_of_gt (hcb₁_lt.trans hlt₁₂) hcb₁_lt] at hx_surv
        exact ⟨hxIcc, fun n h ↦ hx_surv n (Ioo_subset_Ioo_right hb₁₂ h)⟩
  · conv_rhs => rw [survivorSet_def, ite_eq_right hab₁]
    rw [survivorSet_def]
    split_ifs
    · exact fun _ hx ↦ hx.1
    · exact Subset.rfl

/-- Left-endpoint monotonicity of survivor sets: whenever $a_1 \le a_2 \le c$, shrinking the left
hole endpoint shrinks the survivor set ($S_f(a_1, b) \subseteq S_f(a_2, b)$), including at
critical-endpoint and empty holes. -/
theorem survivorSet_mono_left (f : ℝ → ℝ) {c a₁ a₂ b : ℝ}
    (ha₁₂ : a₁ ≤ a₂) (ha₂c : a₂ ≤ c) :
    survivorSet f c a₁ b ⊆ survivorSet f c a₂ b := by
  by_cases ha₂b : a₂ < b
  · have ha₁b : a₁ < b := ha₁₂.trans_lt ha₂b
    rcases ha₁₂.eq_or_lt with rfl | hlt₁₂
    · exact Subset.rfl
    · rw [survivorSet_def, ite_eq_left ha₁b, survivorSet_def, ite_eq_left ha₂b]
      rintro x ⟨hxIcc, hx_surv⟩
      rcases ha₂c.eq_or_lt with ha₂_eq | ha₂c_lt
      · subst a₂
        have hne : ∀ n : ℕ, (completedMap f c a₁ b)^[n] x ≠ c := fun n h ↦
          hx_surv n (by rw [h]; exact ⟨hlt₁₂, ha₂b⟩)
        refine ⟨hxIcc, fun n ↦ ?_⟩
        rw [iterate_completedMap_eq_of_forall_ne_c a₁ b c b x (fun j _ ↦ hne j)]
        exact fun h ↦ hx_surv n (Ioo_subset_Ioo_left ha₁₂ h)
      · rw [completedMap_eq_of_lt (hlt₁₂.trans ha₂c_lt) ha₂c_lt] at hx_surv
        exact ⟨hxIcc, fun n h ↦ hx_surv n (Ioo_subset_Ioo_left ha₁₂ h)⟩
  · conv_rhs => rw [survivorSet_def, ite_eq_right ha₂b]
    rw [survivorSet_def]
    split_ifs
    · exact fun _ hx ↦ hx.1
    · exact Subset.rfl

private theorem coverEntropy_eq_of_eqOn_mapsTo {X : Type*} [UniformSpace X]
    {T₁ T₂ : X → X} {F : Set X} (h₁ : MapsTo T₁ F F) (heq : EqOn T₁ T₂ F) :
    Dynamics.coverEntropy T₁ F = Dynamics.coverEntropy T₂ F := by
  have h₂ : MapsTo T₂ F F := h₁.congr heq
  have hrest : h₁.restrict T₁ F F = h₂.restrict T₂ F F :=
    funext fun x ↦ Subtype.ext (heq x.2)
  rw [← Dynamics.coverEntropy_restrict h₁, ← Dynamics.coverEntropy_restrict h₂, hrest]

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

private theorem survivorEntropy_eq_of_survivorSet_eq_aux (hf : IsDecreasingLorenzMap f c)
    {a b b' : ℝ} (ha : a ≤ c) (hcb : c ≤ b) (hbb' : b < b')
    (hS : survivorSet f c a b' = survivorSet f c a b) :
    survivorEntropy f c a b' = survivorEntropy f c a b := by
  have hcb' : c < b' := hcb.trans_lt hbb'
  have hab' : a < b' := ha.trans_lt hcb'
  rcases hcb.eq_or_lt with hcb_eq | hcb_lt
  · subst b
    rcases ha.eq_or_lt with hac_eq | hac_lt
    · subst a
      exfalso
      let m := (c + min b' 1) / 2
      have hb'_min : c < min b' 1 := lt_min hcb' hf.c_lt_one
      have hm_Icc : m ∈ Icc 0 1 :=
        ⟨by dsimp [m]; linarith [hf.c_pos], by dsimp [m]; linarith [min_le_right b' 1]⟩
      have hm_Ioo : m ∈ Ioo c b' :=
        ⟨by dsimp [m]; linarith, (by dsimp [m]; linarith : m < min b' 1).trans_le (min_le_left _ _)⟩
      have hm_in : m ∈ survivorSet f c c b' := by rwa [hS, survivorSet_empty_hole]
      rw [survivorSet_def, ite_eq_left hab'] at hm_in
      exact hm_in.2 0 hm_Ioo
    · rw [survivorEntropy_def, ite_eq_left hab', survivorEntropy_def, ite_eq_left hac_lt]
      have hc_not : c ∉ survivorSet f c a b' := by
        rw [survivorSet_def, ite_eq_left hab']
        exact fun h ↦ h.2 0 ⟨hac_lt, hcb'⟩
      have heq : EqOn (completedMap f c a b') (completedMap f c a c) (survivorSet f c a b') := by
        intro x hx
        have hne : x ≠ c := fun h ↦ hc_not (h ▸ hx)
        rw [completedMap_of_ne f hne, completedMap_of_ne f hne]
      rw [coverEntropy_eq_of_eqOn_mapsTo (hf.mapsTo_survivorSet a b') heq, hS]
  · have hab : a < b := ha.trans_lt hcb_lt
    rw [survivorEntropy_def, ite_eq_left hab', survivorEntropy_def, ite_eq_left hab,
      completedMap_eq_of_gt hcb' hcb_lt, hS]

/-- For any decreasing Lorenz map with $a \le c$ and right hole endpoints $b, b' \in [c, 1)$,
equality of survivor sets $S_f(a, b') = S_f(a, b)$ implies equality of survivor topological
entropies $h_{\mathrm{top}}(S_f(a, b')) = h_{\mathrm{top}}(S_f(a, b))$. -/
theorem survivorEntropy_eq_of_survivorSet_eq (hf : IsDecreasingLorenzMap f c)
    {a b b' : ℝ} (ha : a ≤ c) (hb : b ∈ Ico c 1) (hb' : b' ∈ Ico c 1)
    (hS : survivorSet f c a b' = survivorSet f c a b) :
    survivorEntropy f c a b' = survivorEntropy f c a b := by
  rcases lt_trichotomy b b' with hlt | rfl | hgt
  · exact hf.survivorEntropy_eq_of_survivorSet_eq_aux ha hb.1 hlt hS
  · rfl
  · exact (hf.survivorEntropy_eq_of_survivorSet_eq_aux ha hb'.1 hgt hS.symm).symm

end IsDecreasingLorenzMap

/-! ### 2. Symbolic and geometric entropy bifurcation sets -/

/-- Symbolic topological-entropy right-boundary bifurcation set $B(\mathbf{a})$: right-boundary
sequences $\mathbf{b} \in \mathrm{rightBoundarySeqs}$ every cylinder neighborhood of which contains
another right-boundary sequence $\mathbf{b}'$ with
$h_{\mathrm{top}}(\Omega(\mathbf{a}, \mathbf{b}'))
\ne h_{\mathrm{top}}(\Omega(\mathbf{a}, \mathbf{b}))$. -/
def symEntropyBifurcationSet (ba : ℕ → Sym) : Set (ℕ → Sym) :=
  {bb ∈ rightBoundarySeqs | ∀ n : ℕ, 1 ≤ n →
    ∃ bb' ∈ rightBoundarySeqs,
      bb' ≠ bb ∧ prefixWord bb' n = prefixWord bb n ∧
        symEntropy (omegaSpace ba bb') ≠ symEntropy (omegaSpace ba bb)}

theorem symEntropyBifurcationSet_def (ba : ℕ → Sym) :
    symEntropyBifurcationSet ba =
      {bb ∈ rightBoundarySeqs | ∀ n : ℕ, 1 ≤ n →
        ∃ bb' ∈ rightBoundarySeqs,
          bb' ≠ bb ∧ prefixWord bb' n = prefixWord bb n ∧
            symEntropy (omegaSpace ba bb') ≠ symEntropy (omegaSpace ba bb)} := rfl

@[simp, grind =] theorem mem_symEntropyBifurcationSet_iff {ba bb : ℕ → Sym} :
    bb ∈ symEntropyBifurcationSet ba ↔
      bb ∈ rightBoundarySeqs ∧ ∀ n : ℕ, 1 ≤ n →
        ∃ bb' ∈ rightBoundarySeqs,
          bb' ≠ bb ∧ prefixWord bb' n = prefixWord bb n ∧
            symEntropy (omegaSpace ba bb') ≠ symEntropy (omegaSpace ba bb) := Iff.rfl

/-- Every symbolic entropy bifurcation sequence belongs to the symbolic survivor-set bifurcation
set: $B(\mathbf{a}) \subseteq E(\mathbf{a})$. -/
theorem symEntropyBifurcationSet_subset_symBifurcationSet (ba : ℕ → Sym) :
    symEntropyBifurcationSet ba ⊆ symBifurcationSet ba := by
  intro bb ⟨hbb, h⟩
  refine ⟨hbb, fun n hn ↦ ?_⟩
  obtain ⟨bb', hbb', hne, hpref, hent⟩ := h n hn
  exact ⟨bb', hbb', hne, hpref, fun heq ↦ hent (congrArg symEntropy heq)⟩

/-- Local cylinder constancy of symbolic entropy outside $B(\mathbf{a})$: for every
$\mathbf{b} \in \mathrm{rightBoundarySeqs} \setminus B(\mathbf{a})$, some cylinder neighborhood of
length $n \ge 1$ in $\mathrm{rightBoundarySeqs}$ has constant symbolic entropy. -/
theorem exists_prefixWord_symEntropy_eq_of_notMem {ba bb : ℕ → Sym}
    (hbb : bb ∈ rightBoundarySeqs) (hnot : bb ∉ symEntropyBifurcationSet ba) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ bb' ∈ rightBoundarySeqs,
      prefixWord bb' n = prefixWord bb n →
        symEntropy (omegaSpace ba bb') = symEntropy (omegaSpace ba bb) := by
  rw [mem_symEntropyBifurcationSet_iff, not_and] at hnot
  have hex := hnot hbb
  push Not at hex
  obtain ⟨n, hn, hconst⟩ := hex
  refine ⟨n, hn, fun bb' hbb' hpref ↦ ?_⟩
  by_cases hne : bb' = bb
  · rw [hne]
  · exact hconst bb' hbb' hne hpref

/-- Geometric right-boundary topological-entropy bifurcation set $B_f(a)$ for open dynamical
systems around critical point $c$ with fixed left hole endpoint $a$. -/
noncomputable def geomEntropyBifurcationSet (f : ℝ → ℝ) (c a : ℝ) : Set ℝ :=
  {b ∈ Ico c 1 | ∀ δ : ℝ, 0 < δ →
    ∃ b' ∈ Ico c 1, 0 < |b - b'| ∧ |b - b'| < δ ∧
      survivorEntropy f c a b' ≠ survivorEntropy f c a b}

theorem geomEntropyBifurcationSet_def (f : ℝ → ℝ) (c a : ℝ) :
    geomEntropyBifurcationSet f c a =
      {b ∈ Ico c 1 | ∀ δ : ℝ, 0 < δ →
        ∃ b' ∈ Ico c 1, 0 < |b - b'| ∧ |b - b'| < δ ∧
          survivorEntropy f c a b' ≠ survivorEntropy f c a b} := rfl

@[simp, grind =] theorem mem_geomEntropyBifurcationSet_iff {f : ℝ → ℝ} {c a b : ℝ} :
    b ∈ geomEntropyBifurcationSet f c a ↔
      b ∈ Ico c 1 ∧ ∀ δ : ℝ, 0 < δ →
        ∃ b' ∈ Ico c 1, 0 < |b - b'| ∧ |b - b'| < δ ∧
          survivorEntropy f c a b' ≠ survivorEntropy f c a b := Iff.rfl

/-- Geometric right-boundary entropy bifurcation set $B(a)$ of the negative doubling map
$T_{-2}$. -/
noncomputable abbrev negDoublingEntropyBifurcationSet (a : ℝ) : Set ℝ :=
  geomEntropyBifurcationSet negDoublingMap (1 / 2) a

/-- For every decreasing Lorenz map and fixed $a \le c$, the geometric entropy bifurcation set is
contained in the geometric survivor-set bifurcation set: $B_f(a) \subseteq E_f(a)$. -/
theorem IsDecreasingLorenzMap.geomEntropyBifurcationSet_subset_geomBifurcationSet
    {f : ℝ → ℝ} {c a : ℝ} (hf : IsDecreasingLorenzMap f c) (ha : a ≤ c) :
    geomEntropyBifurcationSet f c a ⊆ geomBifurcationSet f c a := by
  intro b ⟨hb, h⟩
  refine ⟨hb, fun δ hδ ↦ ?_⟩
  obtain ⟨b', hb', hpos, hlt, hent⟩ := h δ hδ
  exact ⟨b', hb', hpos, hlt, fun hS ↦ hent (hf.survivorEntropy_eq_of_survivorSet_eq ha hb hb' hS)⟩

/-- For every $a \le 1 / 2$, $B(a) \subseteq E(a)$ for the negative doubling map $T_{-2}$. -/
theorem negDoublingEntropyBifurcationSet_subset_negDoublingBifurcationSet {a : ℝ}
    (ha : a ≤ 1 / 2) :
    negDoublingEntropyBifurcationSet a ⊆ negDoublingBifurcationSet a :=
  isDecreasingLorenzMap_negDoublingMap.geomEntropyBifurcationSet_subset_geomBifurcationSet ha

/-- Local constancy of $b' \mapsto S_f(a, b')$ relative to $[c, 1)$ at every parameter
$b \in [c, 1) \setminus E_f(a)$. -/
theorem exists_survivorSet_eq_of_notMem_geomBifurcationSet {f : ℝ → ℝ} {c a b : ℝ}
    (hb : b ∈ Ico c 1) (hnot : b ∉ geomBifurcationSet f c a) :
    ∃ δ > 0, ∀ b' ∈ Ico c 1, |b - b'| < δ → survivorSet f c a b' = survivorSet f c a b := by
  rw [mem_geomBifurcationSet_iff, not_and] at hnot
  have hex := hnot hb
  push Not at hex
  obtain ⟨δ, hδ, hconst⟩ := hex
  refine ⟨δ, hδ, fun b' hb' hdist ↦ ?_⟩
  by_cases hbb' : b = b'
  · rw [hbb']
  · exact hconst b' hb' (abs_pos.mpr (sub_ne_zero.mpr hbb')) hdist

/-- Local constancy of $b' \mapsto h_{\mathrm{top}}(S_f(a, b'))$ relative to $[c, 1)$ at every
parameter $b \in [c, 1) \setminus B_f(a)$. -/
theorem exists_survivorEntropy_eq_of_notMem_geomEntropyBifurcationSet {f : ℝ → ℝ} {c a b : ℝ}
    (hb : b ∈ Ico c 1) (hnot : b ∉ geomEntropyBifurcationSet f c a) :
    ∃ δ > 0, ∀ b' ∈ Ico c 1, |b - b'| < δ →
      survivorEntropy f c a b' = survivorEntropy f c a b := by
  rw [mem_geomEntropyBifurcationSet_iff, not_and] at hnot
  have hex := hnot hb
  push Not at hex
  obtain ⟨δ, hδ, hconst⟩ := hex
  refine ⟨δ, hδ, fun b' hb' hdist ↦ ?_⟩
  by_cases hbb' : b = b'
  · rw [hbb']
  · exact hconst b' hb' (abs_pos.mpr (sub_ne_zero.mpr hbb')) hdist

/-! ### 3. Geometric self-survival characterization and pullback-null transfer -/

private noncomputable def finSurvivorSet (f : ℝ → ℝ) (c u v : ℝ) : ℕ → Set ℝ
  | 0 => Icc 0 1 \ Ioo u v
  | n + 1 => (Icc 0 1 \ Ioo u v) ∩ completedMap f c u v ⁻¹' finSurvivorSet f c u v n

private theorem isClosed_and_mem_finSurvivorSet {f : ℝ → ℝ} {c u v : ℝ}
    (hf : IsDecreasingLorenzMap f c) (huc : u ≤ c) (hcv : c ≤ v) (huv : u < v) (n : ℕ) :
    IsClosed (finSurvivorSet f c u v n) ∧
      (∀ x, x ∈ finSurvivorSet f c u v n ↔
        x ∈ Icc 0 1 ∧ ∀ j ≤ n, (completedMap f c u v)^[j] x ∉ Ioo u v) := by
  let T := completedMap f c u v
  let S₀ : Set ℝ := Icc 0 1 \ Ioo u v
  have hS₀_closed : IsClosed S₀ := isClosed_Icc.sdiff isOpen_Ioo
  have hcont : ContinuousOn T S₀ := hf.continuousOn_completedMap huc hcv huv
  induction n with
  | zero =>
    refine ⟨hS₀_closed, fun x ↦ ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩, fun ⟨hx, hnot⟩ ↦ ?_⟩⟩
    · rw [Nat.le_zero.mp hj]; exact hnot
    · exact ⟨hx, hnot 0 le_rfl⟩
  | succ n ih =>
    refine ⟨hcont.preimage_isClosed_of_isClosed hS₀_closed ih.1, fun x ↦ ?_⟩
    rw [finSurvivorSet, mem_inter_iff, mem_preimage, ih.2]
    refine ⟨fun ⟨⟨hx, hx0⟩, _, hTnot⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩, fun ⟨hx, hnot⟩ ↦ ?_⟩
    · cases j with
      | zero => exact hx0
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact hTnot j (Nat.le_of_succ_le_succ hj)
    · refine ⟨⟨hx, hnot 0 (Nat.zero_le _)⟩, hf.mapsTo_completedMap u v hx, fun j hj ↦ ?_⟩
      rw [← Function.iterate_succ_apply]
      exact hnot (j + 1) (Nat.succ_le_succ hj)

private theorem survivorSet_subset_finSurvivorSet {f : ℝ → ℝ} {c u v : ℝ}
    (hf : IsDecreasingLorenzMap f c) (huc : u ≤ c) (hcv : c ≤ v) (huv : u < v) (n : ℕ) :
    survivorSet f c u v ⊆ finSurvivorSet f c u v n := by
  intro x hx
  rw [survivorSet_def, ite_eq_left huv] at hx
  exact ((isClosed_and_mem_finSurvivorSet hf huc hcv huv n).2 x).mpr
    ⟨hx.1, fun j _ ↦ hx.2 j⟩

namespace IsDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Geometric self-survival characterization: for any decreasing Lorenz map $f$ with critical
point $c$ and fixed left hole endpoint $a \le c$, a right hole parameter $b \in [c, 1)$ belongs to
$E_f(a)$ if and only if $b \in S_f(a, b)$, i.e.,
$E_f(a) = \{b \in [c, 1) \mid b \in S_f(a, b)\}$. -/
theorem geomBifurcationSet_eq_self_survivorSet (hf : IsDecreasingLorenzMap f c) {a : ℝ}
    (ha : a ≤ c) :
    geomBifurcationSet f c a = {b ∈ Ico c 1 | b ∈ survivorSet f c a b} := by
  refine Subset.antisymm (fun b hb_bif ↦ ⟨hb_bif.1, ?_⟩) (fun b ⟨hb, hbS⟩ ↦ ⟨hb, fun δ hδ ↦ ?_⟩)
  · by_contra hb_notS
    have hbIcc : b ∈ Icc 0 1 := ⟨hf.c_pos.le.trans hb_bif.1.1, hb_bif.1.2.le⟩
    rcases hb_bif.1.1.eq_or_lt with hcb_eq | hcb_lt
    · subst b
      have hac_lt : a < c := lt_of_le_of_ne ha fun heq ↦ by
        subst a; rw [survivorSet_empty_hole] at hb_notS; exact hb_notS hbIcc
      have hex : ∃ r : ℕ, (completedMap f c a c)^[r] c ∈ Ioo a c := by
        rw [survivorSet_def, ite_eq_left hac_lt] at hb_notS
        by_contra hnone; push Not at hnone; exact hb_notS ⟨hbIcc, hnone⟩
      obtain ⟨r, hr_in⟩ := hex
      have hb_notK : c ∉ finSurvivorSet f c a c r := fun hK ↦
        (((isClosed_and_mem_finSurvivorSet hf ha le_rfl hac_lt r).2 c).mp hK).2 r le_rfl hr_in
      have hopen : IsOpen ((finSurvivorSet f c a c r)ᶜ) :=
        (isClosed_and_mem_finSurvivorSet hf ha le_rfl hac_lt r).1.isOpen_compl
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hopen c hb_notK
      let δ := min (δ₀ / 2) ((1 - c) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr hb_bif.1.2))
      have hU_disj : ∀ y ∈ Ico c (c + δ₀), y ∉ finSurvivorSet f c a c r := fun y hy hK ↦
        hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
          linarith [hy.2]) hK
      have hconst : ∀ t ∈ Ico c 1, |c - t| < δ → survivorSet f c a t = survivorSet f c a c := by
        intro t ht hdist
        rcases ht.1.eq_or_lt with hct | hct_lt
        · rw [hct]
        · refine Subset.antisymm (survivorSet_anti_right f le_rfl hct_lt.le) fun x hxS ↦ ?_
          have hab_t : a < t := hac_lt.trans hct_lt
          have ht_lt_δ₀ : t < c + δ₀ := by
            have : t - c < δ := by rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hct_lt)] at hdist
            have : δ ≤ δ₀ / 2 := min_le_left _ _
            linarith
          have hiter_notU : ∀ n : ℕ, (completedMap f c a c)^[n] x ∉ Ico c (c + δ₀) := fun n hU ↦
            hU_disj _ hU (survivorSet_subset_finSurvivorSet hf ha le_rfl hac_lt r
              ((hf.mapsTo_survivorSet a c).iterate n hxS))
          have hiter_ne_c : ∀ n : ℕ, (completedMap f c a c)^[n] x ≠ c := fun n h ↦
            hiter_notU n (by rw [h]; exact ⟨le_rfl, by linarith⟩)
          rw [survivorSet_def, ite_eq_left hac_lt] at hxS
          rw [survivorSet_def, ite_eq_left hab_t]
          refine ⟨hxS.1, fun n ↦ ?_⟩
          rw [iterate_completedMap_eq_of_forall_ne_c a c a t x (fun j _ ↦ hiter_ne_c j)]
          intro h_in
          rcases lt_or_ge ((completedMap f c a c)^[n] x) c with hlt_c | hge_c
          · exact hxS.2 n ⟨h_in.1, hlt_c⟩
          · exact hiter_notU n ⟨hge_c, h_in.2.trans ht_lt_δ₀⟩
      obtain ⟨t, ht, _, hdist, hne_S⟩ := hb_bif.2 δ hδ_pos
      exact hne_S (hconst t ht hdist)
    · have hab : a < b := ha.trans_lt hcb_lt
      have hex : ∃ r : ℕ, (completedMap f c a b)^[r] b ∈ Ioo a b := by
        rw [survivorSet_def, ite_eq_left hab] at hb_notS
        by_contra hnone; push Not at hnone; exact hb_notS ⟨hbIcc, hnone⟩
      obtain ⟨r, hr_in⟩ := hex
      let yr := (completedMap f c a b)^[r] b
      have hm_lt_b : max c yr < b := max_lt hcb_lt hr_in.2
      let d := (max c yr + b) / 2
      have hcd : c < d := (le_max_left c yr).trans_lt (by dsimp [d]; linarith)
      have hyr_d : yr < d := (le_max_right c yr).trans_lt (by dsimp [d]; linarith)
      have hdb : d < b := by dsimp [d]; linarith
      have had : a < d := ha.trans_lt hcd
      have hb_notK : b ∉ finSurvivorSet f c a d r := fun hK ↦ by
        have hnot := ((isClosed_and_mem_finSurvivorSet hf ha hcd.le had r).2 b).mp hK
        rw [completedMap_eq_of_gt hcd hcb_lt] at hnot
        exact hnot.2 r le_rfl ⟨hr_in.1, hyr_d⟩
      have hopen : IsOpen (Ioo d 1 \ finSurvivorSet f c a d r) :=
        isOpen_Ioo.sdiff (isClosed_and_mem_finSurvivorSet hf ha hcd.le had r).1
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hopen b ⟨⟨hdb, hb_bif.1.2⟩, hb_notK⟩
      let δ := δ₀ / 2
      have hδ_pos : 0 < δ := half_pos hδ₀
      have hsub_sym : ∀ u v : ℝ, u ∈ Metric.ball b δ → v ∈ Metric.ball b δ →
          survivorSet f c a u ⊆ survivorSet f c a v := by
        intro u v hu hv x hxS
        have hu_in := hball (Metric.ball_subset_ball (by dsimp [δ]; linarith) hu)
        have hv_in := hball (Metric.ball_subset_ball (by dsimp [δ]; linarith) hv)
        have hcu : c < u := hcd.trans hu_in.1.1
        have hcv : c < v := hcd.trans hv_in.1.1
        have hau : a < u := ha.trans_lt hcu
        have hav : a < v := ha.trans_lt hcv
        have hx_d : x ∈ survivorSet f c a d :=
          survivorSet_anti_right f hcd.le hu_in.1.1.le hxS
        rw [survivorSet_def, ite_eq_left hau] at hxS
        rw [survivorSet_def, ite_eq_left hav]
        refine ⟨hxS.1, fun n h_in ↦ ?_⟩
        rw [completedMap_eq_of_gt hcv hcu] at h_in
        let zn := (completedMap f c a u)^[n] x
        have hzn_K : zn ∈ finSurvivorSet f c a d r := by
          have hzn_Sd : (completedMap f c a d)^[n] x ∈ survivorSet f c a d :=
            (hf.mapsTo_survivorSet a d).iterate n hx_d
          rw [completedMap_eq_of_gt hcd hcu] at hzn_Sd
          exact survivorSet_subset_finSurvivorSet hf ha hcd.le had r hzn_Sd
        rcases le_or_gt v u with hvu | huv_lt
        · exact hxS.2 n ⟨h_in.1, h_in.2.trans_le hvu⟩
        · have hge_u : u ≤ zn := not_lt.mp fun hlt_u ↦ hxS.2 n ⟨h_in.1, hlt_u⟩
          have hzn_ball : zn ∈ Metric.ball b δ₀ := by
            rw [Metric.mem_ball, Real.dist_eq] at hu hv ⊢
            rw [abs_sub_lt_iff] at hu hv ⊢
            have hzn_v : zn < v := h_in.2
            exact ⟨by dsimp [δ] at hu hv; linarith, by dsimp [δ] at hu hv; linarith⟩
          exact (hball hzn_ball).2 hzn_K
      obtain ⟨t, _, _, hdist, hne_S⟩ := hb_bif.2 δ hδ_pos
      have ht_ball : t ∈ Metric.ball b δ := by
        rwa [Metric.mem_ball, Real.dist_eq, abs_sub_comm]
      have hb_ball : b ∈ Metric.ball b δ := Metric.mem_ball_self hδ_pos
      exact hne_S (Subset.antisymm (hsub_sym t b ht_ball hb_ball) (hsub_sym b t hb_ball ht_ball))
  · let η := min (δ / 2) ((1 - b) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hb.2))
    let b' := b + η
    have hb'_Ico : b' ∈ Ico c 1 :=
      ⟨hb.1.trans (by dsimp [b']; linarith),
        by dsimp [b']; linarith [min_le_right (δ / 2) ((1 - b) / 2)]⟩
    have hab' : a < b' := ha.trans_lt (hb.1.trans_lt (by dsimp [b']; linarith))
    refine ⟨b', hb'_Ico, ?_, ?_, fun hS ↦ ?_⟩
    · rw [show b - b' = -η by dsimp [b']; ring, abs_neg, abs_of_pos hη_pos]; exact hη_pos
    · rw [show b - b' = -η by dsimp [b']; ring, abs_neg, abs_of_pos hη_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · by_cases hab : a < b
      · have hb_in' : b ∈ survivorSet f c a b' := hS ▸ hbS
        rw [survivorSet_def, ite_eq_left hab'] at hb_in'
        exact hb_in'.2 0 ⟨hab, by dsimp [b']; linarith⟩
      · have hac_eq : a = c := le_antisymm ha (hb.1.trans (not_lt.mp hab))
        have hbc_eq : b = c := le_antisymm ((not_lt.mp hab).trans ha) hb.1
        subst a; subst b
        let m := (c + b') / 2
        have hm_Icc : m ∈ Icc 0 1 :=
          ⟨by dsimp [m]; linarith [hf.c_pos, hb'_Ico.1], by dsimp [m]; linarith [hb'_Ico.2]⟩
        have hm_in' : m ∈ survivorSet f c c b' := by
          rw [hS, survivorSet_empty_hole]; exact hm_Icc
        rw [survivorSet_def, ite_eq_left hab'] at hm_in'
        exact hm_in'.2 0 ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩

/-- Pointwise self-survival membership equivalence for `geomBifurcationSet f c a` when $a \le c$. -/
theorem mem_geomBifurcationSet_iff_mem_survivorSet (hf : IsDecreasingLorenzMap f c)
    {a b : ℝ} (ha : a ≤ c) :
    b ∈ geomBifurcationSet f c a ↔ b ∈ Ico c 1 ∧ b ∈ survivorSet f c a b := by
  rw [hf.geomBifurcationSet_eq_self_survivorSet ha, mem_ofPred_eq]

end IsDecreasingLorenzMap

/-- Geometric self-survival characterization for the negative doubling map $T_{-2}$ ($a \le 1 / 2$):
$E(a) = \{b \in [1 / 2, 1) \mid b \in S_{-2}(a, b)\}$. -/
theorem negDoublingBifurcationSet_eq_self_survivorSet {a : ℝ} (ha : a ≤ 1 / 2) :
    negDoublingBifurcationSet a =
      {b ∈ Ico (1 / 2) 1 | b ∈ survivorSet negDoublingMap (1 / 2) a b} :=
  isDecreasingLorenzMap_negDoublingMap.geomBifurcationSet_eq_self_survivorSet ha

/-- Pullback-null condition `(P)` for an expansive decreasing Lorenz map $f$ at left hole endpoint
$a$: the parameter pullback $\Phi_f^{-1}(E_{-2}(\pi_{-2}(\tau_f(a-)))) \subseteq [c, 1)$ has
Lebesgue measure zero. -/
def PullbackNullCondition (f : ℝ → ℝ) (c a : ℝ) : Prop :=
  MeasureTheory.volume
    {b ∈ Ico c 1 |
      paramTransfer f c b ∈ negDoublingBifurcationSet (piNegTwo (lowerItinerary f c a))} = 0

theorem pullbackNullCondition_def (f : ℝ → ℝ) (c a : ℝ) :
    PullbackNullCondition f c a =
      (MeasureTheory.volume
        {b ∈ Ico c 1 |
          paramTransfer f c b ∈
            negDoublingBifurcationSet (piNegTwo (lowerItinerary f c a))} = 0) := rfl

@[simp, grind =] theorem pullbackNullCondition_iff {f : ℝ → ℝ} {c a : ℝ} :
    PullbackNullCondition f c a ↔
      MeasureTheory.volume
        {b ∈ Ico c 1 |
          paramTransfer f c b ∈
            negDoublingBifurcationSet (piNegTwo (lowerItinerary f c a))} = 0 := Iff.rfl

namespace IsExpansiveDecreasingLorenzMap

variable {f : ℝ → ℝ} {c : ℝ}

/-- Self-survival characterization specialized to topologically expansive decreasing Lorenz maps. -/
theorem geomBifurcationSet_eq_self_survivorSet (hf : IsExpansiveDecreasingLorenzMap f c)
    {a : ℝ} (ha : a ≤ c) :
    geomBifurcationSet f c a = {b ∈ Ico c 1 | b ∈ survivorSet f c a b} :=
  hf.isDecreasingLorenzMap.geomBifurcationSet_eq_self_survivorSet ha

/-- Parameter-transfer inclusion for topologically expansive decreasing Lorenz maps: for every
$a \in (0, c]$, $E_f(a) \subseteq C(f) \cup \Phi_f^{-1}(E_{-2}(\pi_{-2}(\tau_f(a-))))$. -/
theorem geomBifurcationSet_subset_precritical_union_preimage
    (hf : IsExpansiveDecreasingLorenzMap f c) {a : ℝ} (ha : a ∈ Ioc 0 c) :
    geomBifurcationSet f c a ⊆
      precriticalSet f c ∪
        {b ∈ Ico c 1 |
          paramTransfer f c b ∈
            negDoublingBifurcationSet (piNegTwo (lowerItinerary f c a))} := by
  let hD := hf.isDecreasingLorenzMap
  have haIcc : a ∈ Icc 0 1 := ⟨ha.1.le, ha.2.trans hD.c_lt_one.le⟩
  intro b hb_bif
  obtain ⟨hb, hbS⟩ := (hD.mem_geomBifurcationSet_iff_mem_survivorSet ha.2).mp hb_bif
  by_cases hbC : b ∈ precriticalSet f c
  · exact Or.inl hbC
  · right
    have hcb_lt : c < b := lt_of_le_of_ne hb.1 fun heq ↦ hbC <| by
      rw [mem_precriticalSet_iff]; exact ⟨0, by rw [hD.precriticalLevel_zero]; exact heq.symm⟩
    have hab : a < b := ha.2.trans_lt hcb_lt
    have hbIcc : b ∈ Icc 0 1 := ⟨hD.c_pos.le.trans hb.1, hb.2.le⟩
    have hbc : b ∈ Icc 0 1 \ precriticalSet f c := ⟨hbIcc, hbC⟩
    let ba := lowerItinerary f c a
    let bb := upperItinerary f c b
    let m := piNegTwo ba
    let ε := paramTransfer f c b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hm_half, _, hε_lt_one, _, hcb_imp, _⟩ :=
      hf.twoHoles_bounds ha hb
    have hε_gt_half : 1 / 2 < ε := (hcb_imp hcb_lt).2
    have hm_lt_ε : m < ε := hm_half.trans_lt hε_gt_half
    have hbb_it : bb = itinerary f c b := hD.upperItinerary_eq_itinerary hbc
    have hbb_om : bb ∈ omegaSpace ba bb := by
      refine mem_omegaSpace_iff_altLe_or_altLe.mpr fun n ↦ ?_
      obtain ⟨heq_it, hfn_mem, _⟩ := hD.iterate_completedMap_eq_of_notMem_precriticalSet a b hbc n
      have hnot_Ioo : f^[n] b ∉ Ioo a b := by
        rw [survivorSet_def, ite_eq_left hab] at hbS; exact heq_it ▸ hbS.2 n
      have hshift_n : shift n bb = itinerary f c (f^[n] b) := by rw [hbb_it, shift_itinerary]
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot_Ioo
      rcases hnot_Ioo with hle_a | hge_b
      · left
        rw [hshift_n]
        rcases hle_a.eq_or_lt with heq_a | hlt_a
        · rw [← hD.lowerItinerary_eq_itinerary hfn_mem, heq_a]; exact altLe_refl ba
        · rw [← hD.upperItinerary_eq_itinerary hfn_mem]
          exact altLe_of_altLt (hf.altLt_upper_lower_of_lt hfn_mem.1 haIcc hlt_a)
      · right
        rw [hshift_n]
        rcases hge_b.eq_or_lt with heq_b | hgt_b
        · rw [← heq_b, ← hbb_it]; exact altLe_refl bb
        · rw [← hD.lowerItinerary_eq_itinerary hfn_mem]
          exact altLe_of_altLt (hf.altLt_upper_lower_of_lt hbIcc hfn_mem.1 hgt_b)
    have hno_ell_r : ∀ n : ℕ, shift n bb ≠ ellZero ∧ shift n bb ≠ rZero := by
      intro n
      obtain ⟨_, hfn_mem, hfn_ne⟩ := hD.iterate_completedMap_eq_of_notMem_precriticalSet a b hbc n
      have hshift_n : shift n bb = itinerary f c (f^[n] b) := by rw [hbb_it, shift_itinerary]
      have hfn_mem_om : shift n bb ∈ omegaSpace (kneadingNeg f c) (kneadingPos f c) := by
        rw [← hD.kneadingSpace_eq_omegaSpace, hshift_n, ← hD.lowerItinerary_eq_itinerary hfn_mem]
        exact hD.lowerItinerary_mem_kneadingSpace hfn_mem.1
      refine ⟨fun hell ↦ ?_, fun hr ↦ ?_⟩
      · have hkN_eq : kneadingNeg f c = ellZero := by
          have h1 : altLe (kneadingNeg f c) ellZero := altLe_ellZero_of_head_one hD.kneadingNeg_zero
          have h2 : ¬ altLt (kneadingNeg f c) ellZero := fun hlt ↦
            hfn_mem_om 0 ⟨by simpa [hell] using hlt,
              by simpa [hell] using altLt_of_head_one_two ellZero_zero hD.kneadingPos_zero⟩
          exact altLe_antisymm h1 (not_altLt_iff_altLe.mp h2)
        have hupp_eq : upperItinerary f c (f^[n] b) = kneadingNeg f c := by
          rw [hD.upperItinerary_eq_itinerary hfn_mem, ← hshift_n, hell, hkN_eq]
        rcases lt_or_gt_of_ne hfn_ne with hlt_c | hgt_c
        · have hlt := hf.altLt_upper_lower_of_lt hfn_mem.1 hD.c_mem_Icc hlt_c
          rw [← kneadingNeg_def, hupp_eq] at hlt
          exact altLt_irrefl (kneadingNeg f c) hlt
        · have hlt := altLt_of_altLt_of_altLe
            (hf.altLt_upper_lower_of_lt hD.c_mem_Icc hfn_mem.1 hgt_c)
            (hD.altLe_lower_upper hfn_mem.1)
          rw [← kneadingPos_def, hupp_eq] at hlt
          exact altLt_irrefl _ (altLt_trans hlt
            (altLt_of_head_one_two hD.kneadingNeg_zero hD.kneadingPos_zero))
      · have hkP_eq : kneadingPos f c = rZero := by
          have h1 : altLe rZero (kneadingPos f c) := altLe_rZero_of_head_two hD.kneadingPos_zero
          have h2 : ¬ altLt rZero (kneadingPos f c) := fun hlt ↦
            hfn_mem_om 0 ⟨by simpa [hr] using altLt_of_head_one_two hD.kneadingNeg_zero rZero_zero,
              by simpa [hr] using hlt⟩
          exact altLe_antisymm (not_altLt_iff_altLe.mp h2) h1
        have hlow_eq : lowerItinerary f c (f^[n] b) = kneadingPos f c := by
          rw [hD.lowerItinerary_eq_itinerary hfn_mem, ← hshift_n, hr, hkP_eq]
        rcases lt_or_gt_of_ne hfn_ne with hlt_c | hgt_c
        · have hlt := altLt_of_altLe_of_altLt (hD.altLe_lower_upper hfn_mem.1)
            (hf.altLt_upper_lower_of_lt hfn_mem.1 hD.c_mem_Icc hlt_c)
          rw [← kneadingNeg_def, hlow_eq] at hlt
          exact altLt_irrefl _ (altLt_trans
            (altLt_of_head_one_two hD.kneadingNeg_zero hD.kneadingPos_zero) hlt)
        · have hlt := hf.altLt_upper_lower_of_lt hD.c_mem_Icc hfn_mem.1 hgt_c
          rw [← kneadingPos_def, hlow_eq] at hlt
          exact altLt_irrefl (kneadingPos f c) hlt
    have hε_notC : ε ∉ precriticalSet negDoublingMap (1 / 2) := fun hC ↦ by
      obtain ⟨k, hk⟩ := mem_precriticalSet_iff.mp hC
      have hiter : ∀ j ≤ k, negDoublingMap^[j] ε = piNegTwo (shift j bb) := fun j hj ↦ by
        induction j with
        | zero => simp [ε, bb]
        | succ j ih =>
          have hjk : j < k := Nat.lt_of_succ_le hj
          rw [Function.iterate_succ_apply', ih hjk.le,
            negDoublingMap_piNegTwo_of_ne_half (hk.2.1 j hjk ∘ (ih hjk.le).trans), ← shift_add]
      rcases piNegTwo_eq_half_iff.mp ((hiter k le_rfl).symm.trans hk.2.2) with h | h
      · exact (hno_ell_r k).1 h
      · exact (hno_ell_r k).2 h
    obtain ⟨_, _, hiter_ε⟩ :=
      forall_shift_ne_and_iterate_piNegTwo_of_notMem_precriticalSet (u := bb) hε_notC
    refine ⟨hb, ?_⟩
    rw [negDoublingBifurcationSet_eq_self_survivorSet hm_half]
    refine ⟨⟨hε_gt_half.le, hε_lt_one⟩, ?_⟩
    rw [survivorSet_def, ite_eq_left hm_lt_ε]
    refine ⟨piNegTwo_mem_Icc bb, fun n ↦ ?_⟩
    obtain ⟨heq_it, _, _⟩ :=
      isDecreasingLorenzMap_negDoublingMap.iterate_completedMap_eq_of_notMem_precriticalSet
        m ε ⟨piNegTwo_mem_Icc bb, hε_notC⟩ n
    change (completedMap negDoublingMap (1 / 2) m ε)^[n] (piNegTwo bb) ∉ Ioo m ε
    rw [heq_it, hiter_ε n, mem_Ioo, not_and_or, not_lt, not_lt]
    exact (mem_omegaSpace_iff_altLe_or_altLe.mp hbb_om n).elim
      (fun hle ↦ Or.inl (piNegTwo_mono hle)) (fun hge ↦ Or.inr (piNegTwo_mono hge))

/-- Under `PullbackNullCondition f c a`, the geometric right-boundary bifurcation set $E_f(a)$ has
Lebesgue measure zero. -/
theorem volume_geomBifurcationSet_eq_zero_of_pullbackNull
    (hf : IsExpansiveDecreasingLorenzMap f c) {a : ℝ} (ha : a ∈ Ioc 0 c)
    (hP : PullbackNullCondition f c a) :
    MeasureTheory.volume (geomBifurcationSet f c a) = 0 :=
  measure_mono_null (hf.geomBifurcationSet_subset_precritical_union_preimage ha)
    (measure_union_null (hf.isDecreasingLorenzMap.countable_precriticalSet.measure_zero volume) hP)

/-- Under `PullbackNullCondition f c a`, the geometric entropy bifurcation set $B_f(a)$ has
Lebesgue measure zero. -/
theorem volume_geomEntropyBifurcationSet_eq_zero_of_pullbackNull
    (hf : IsExpansiveDecreasingLorenzMap f c) {a : ℝ} (ha : a ∈ Ioc 0 c)
    (hP : PullbackNullCondition f c a) :
    MeasureTheory.volume (geomEntropyBifurcationSet f c a) = 0 :=
  measure_mono_null
    (hf.isDecreasingLorenzMap.geomEntropyBifurcationSet_subset_geomBifurcationSet ha.2)
    (hf.volume_geomBifurcationSet_eq_zero_of_pullbackNull ha hP)

end IsExpansiveDecreasingLorenzMap

/-! ### 4. Lebesgue measure preservation and null bifurcation sets for $T_{-2}$ -/

/-- Borel measurability of `negDoublingMap` on $\mathbb{R}$. -/
theorem measurable_negDoublingMap : Measurable negDoublingMap := by
  rw [funext negDoublingMap_def]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop)
      measurable_const)

private theorem volume_eq_of_subset_and_sdiff_null {A B : Set ℝ}
    (hBA : B ⊆ A) (hnull : volume (A \ B) = 0) : volume A = volume B := by
  have hcov : A ⊆ B ∪ (A \ B) := fun x hx ↦
    by_cases (fun h : x ∈ B ↦ Or.inl h) (fun h ↦ Or.inr ⟨hx, h⟩)
  exact le_antisymm
    ((measure_mono hcov).trans ((measure_union_le B (A \ B)).trans_eq (by rw [hnull, add_zero])))
    (measure_mono hBA)

/-- The negative doubling map $T_{-2}$ preserves restricted Lebesgue measure on $[0, 1]$. -/
theorem measurePreserving_negDoublingMap :
    MeasurePreserving negDoublingMap
      (Measure.restrict volume (Icc (0 : ℝ) 1))
      (Measure.restrict volume (Icc (0 : ℝ) 1)) := by
  have hmeas : Measurable negDoublingMap := measurable_negDoublingMap
  have hnull01 : volume ({0, 1} : Set ℝ) = 0 :=
    ((countable_singleton (1 : ℝ)).insert 0).measure_zero volume
  have hnull3 : volume ({0, 1 / 2, 1} : Set ℝ) = 0 :=
    (((countable_singleton (1 : ℝ)).insert (1 / 2)).insert 0).measure_zero volume
  refine ⟨hmeas, Real.measure_ext_Ioo_rat fun p q ↦ ?_⟩
  rw [Measure.map_apply hmeas measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
    Measure.restrict_apply (hmeas measurableSet_Ioo)]
  let u := max (p : ℝ) 0
  let v := min (q : ℝ) 1
  have hIoo_inter : volume (Ioo (p : ℝ) (q : ℝ) ∩ Icc 0 1) = volume (Ioo u v) := by
    refine volume_eq_of_subset_and_sdiff_null (fun x hx ↦
      ⟨⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩,
        ⟨(le_max_right _ _).trans hx.1.le, hx.2.le.trans (min_le_right _ _)⟩⟩) ?_
    refine measure_mono_null (fun x ⟨⟨hpq, hx01⟩, hnot⟩ ↦ ?_) hnull01
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with hle_u | hge_v
    · have hp_le0 : (p : ℝ) ≤ 0 := not_lt.mp fun hp_pos ↦ by
        have := hle_u.trans_eq (max_eq_left hp_pos.le); linarith [hpq.1]
      exact Or.inl (le_antisymm (hle_u.trans_eq (max_eq_right hp_le0)) hx01.1)
    · have hq_ge1 : 1 ≤ (q : ℝ) := not_lt.mp fun hq_lt ↦ by
        have := (min_eq_left hq_lt.le).symm.trans_le hge_v; linarith [hpq.2]
      exact Or.inr (le_antisymm hx01.2 ((min_eq_right hq_ge1).symm.trans_le hge_v))
  rw [hIoo_inter]
  rcases le_or_gt v u with hvu | huv
  · rw [Ioo_eq_empty (not_lt.mpr hvu), measure_empty]
    refine measure_mono_null (fun x ⟨hx_pre, hx01⟩ ↦ ?_) hnull3
    by_contra hx_not
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_not
    have hx_Ioo : x ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne hx01.1 (Ne.symm hx_not.1), lt_of_le_of_ne hx01.2 hx_not.2.2⟩
    have hfx := isDecreasingLorenzMap_negDoublingMap.apply_mem_Ioo_of_ne hx_Ioo hx_not.2.1
    linarith [max_lt hx_pre.1 hfx.1, lt_min hx_pre.2 hfx.2]
  · have hu0 : 0 ≤ u := le_max_right _ _
    have hv1 : v ≤ 1 := min_le_right _ _
    let L := Ioo ((1 - v) / 2) ((1 - u) / 2)
    let R := Ioo ((2 - v) / 2) ((2 - u) / 2)
    have hLR_sub : L ∪ R ⊆ negDoublingMap ⁻¹' Ioo (p : ℝ) (q : ℝ) ∩ Icc 0 1 := by
      rintro x (hxL | hxR)
      · have hx_lt : x < 1 / 2 := by dsimp [L] at hxL; linarith [hxL.2]
        have hfx : negDoublingMap x = 1 - 2 * x := negDoublingMap_of_lt hx_lt
        have hp_lt : (p : ℝ) < 1 - 2 * x :=
          (le_max_left (p : ℝ) 0).trans_lt (by dsimp [L] at hxL; linarith [hxL.2])
        have hq_gt : 1 - 2 * x < (q : ℝ) := by
          have hvq : v ≤ (q : ℝ) := min_le_left (q : ℝ) 1
          dsimp [L] at hxL; linarith [hxL.1]
        exact ⟨by rw [mem_preimage, hfx]; exact ⟨hp_lt, hq_gt⟩,
          ⟨by dsimp [L] at hxL; linarith [hxL.1], by linarith⟩⟩
      · have hx_gt : 1 / 2 < x := by dsimp [R] at hxR; linarith [hxR.1]
        have hfx : negDoublingMap x = 2 - 2 * x := negDoublingMap_of_gt hx_gt
        have hp_lt : (p : ℝ) < 2 - 2 * x :=
          (le_max_left (p : ℝ) 0).trans_lt (by dsimp [R] at hxR; linarith [hxR.2])
        have hq_gt : 2 - 2 * x < (q : ℝ) := by
          have hvq : v ≤ (q : ℝ) := min_le_left (q : ℝ) 1
          dsimp [R] at hxR; linarith [hxR.1]
        exact ⟨by rw [mem_preimage, hfx]; exact ⟨hp_lt, hq_gt⟩,
          ⟨by linarith, by dsimp [R] at hxR; linarith [hxR.2]⟩⟩
    have hdiff_null :
        volume ((negDoublingMap ⁻¹' Ioo (p : ℝ) (q : ℝ) ∩ Icc 0 1) \ (L ∪ R)) = 0 := by
      refine measure_mono_null (fun x ⟨⟨hx_pre, hx01⟩, hnot_LR⟩ ↦ ?_) hnull3
      by_contra hx_not
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx_not
      have hx_Ioo : x ∈ Ioo 0 1 :=
        ⟨lt_of_le_of_ne hx01.1 (Ne.symm hx_not.1), lt_of_le_of_ne hx01.2 hx_not.2.2⟩
      have hfx := isDecreasingLorenzMap_negDoublingMap.apply_mem_Ioo_of_ne hx_Ioo hx_not.2.1
      have hfx_uv : negDoublingMap x ∈ Ioo u v :=
        ⟨max_lt hx_pre.1 hfx.1, lt_min hx_pre.2 hfx.2⟩
      rcases lt_or_gt_of_ne hx_not.2.1 with hlt | hgt
      · rw [negDoublingMap_of_lt hlt] at hfx_uv
        exact hnot_LR (Or.inl ⟨by linarith [hfx_uv.2], by linarith [hfx_uv.1]⟩)
      · rw [negDoublingMap_of_gt hgt] at hfx_uv
        exact hnot_LR (Or.inr ⟨by linarith [hfx_uv.2], by linarith [hfx_uv.1]⟩)
    have hvol_eq := volume_eq_of_subset_and_sdiff_null hLR_sub hdiff_null
    have hdisj : Disjoint L R := Set.disjoint_left.mpr fun x hxL hxR ↦ by
      dsimp [L, R] at hxL hxR; linarith [hxL.2, hxR.1]
    rw [hvol_eq, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      Real.volume_Ioo]
    have h1 : (1 - u) / 2 - (1 - v) / 2 = (v - u) / 2 := by ring
    have h2 : (2 - u) / 2 - (2 - v) / 2 = (v - u) / 2 := by ring
    rw [h1, h2, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

private theorem negDoublingMap_iterate_on_dyadic :
    ∀ (n k : ℕ), k < 2 ^ n →
      ∀ x ∈ Ioo ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n),
        (∀ j < n, negDoublingMap^[j] x ≠ 1 / 2) ∧
          negDoublingMap^[n] x =
            if Even n then (2 : ℝ) ^ n * x - (k : ℝ) else ((k : ℝ) + 1) - (2 : ℝ) ^ n * x
  | 0, k, hk, x, _ => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    exact ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, by simp⟩
  | n + 1, k, hk, x, hx => by
    let q := k / 2
    have hq_lt : q < 2 ^ n := by rw [pow_succ] at hk; omega
    have hpos_n : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
    have hpos_n1 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := pow_pos two_pos (n + 1)
    have hx_q : x ∈ Ioo ((q : ℝ) / (2 : ℝ) ^ n) (((q : ℝ) + 1) / (2 : ℝ) ^ n) := by
      have hle1 : 2 * q ≤ k := by omega
      have hle2 : k + 1 ≤ 2 * (q + 1) := by omega
      have hcast1 : (2 : ℝ) * (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle1
      have hcast2 : (k : ℝ) + 1 ≤ (2 : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hle2
      refine ⟨?_, ?_⟩
      · calc (q : ℝ) / (2 : ℝ) ^ n
            = (2 * (q : ℝ)) / ((2 : ℝ) ^ (n + 1)) := by rw [pow_succ']; field_simp [hpos_n.ne']
          _ ≤ (k : ℝ) / (2 : ℝ) ^ (n + 1) := div_le_div_of_nonneg_right hcast1 hpos_n1.le
          _ < x := hx.1
      · calc x < ((k : ℝ) + 1) / (2 : ℝ) ^ (n + 1) := hx.2
          _ ≤ (2 * ((q : ℝ) + 1)) / ((2 : ℝ) ^ (n + 1)) :=
              div_le_div_of_nonneg_right hcast2 hpos_n1.le
          _ = ((q : ℝ) + 1) / (2 : ℝ) ^ n := by rw [pow_succ']; field_simp [hpos_n.ne']
    obtain ⟨hne_prev, hval_n⟩ := negDoublingMap_iterate_on_dyadic n q hq_lt x hx_q
    have hmul_bounds : (k : ℝ) < (2 : ℝ) ^ (n + 1) * x ∧ (2 : ℝ) ^ (n + 1) * x < (k : ℝ) + 1 :=
      ⟨(div_lt_iff₀' hpos_n1).mp hx.1, (lt_div_iff₀' hpos_n1).mp hx.2⟩
    have hstep_ne_and_val : negDoublingMap^[n] x ≠ 1 / 2 ∧
        negDoublingMap^[n + 1] x =
          if Even (n + 1) then (2 : ℝ) ^ (n + 1) * x - (k : ℝ)
          else ((k : ℝ) + 1) - (2 : ℝ) ^ (n + 1) * x := by
      rcases Nat.even_or_odd n with he_n | ho_n
      · have hnot_e1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he_n
        rw [ite_eq_left he_n] at hval_n
        rcases eq_or_ne (k % 2) 0 with hmod0 | hmod1
        · have hk_eq : k = 2 * q := by omega
          have hk_r : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hk_eq
          have hlt_half : negDoublingMap^[n] x < 1 / 2 := by
            rw [hval_n]; rw [pow_succ', hk_r] at hmul_bounds; linarith
          refine ⟨hlt_half.ne, ?_⟩
          rw [ite_eq_right hnot_e1, Function.iterate_succ_apply', negDoublingMap_of_lt hlt_half,
            hval_n, pow_succ', hk_r]
          ring
        · have hk_eq : k = 2 * q + 1 := by omega
          have hk_r : (k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hk_eq
          have hgt_half : 1 / 2 < negDoublingMap^[n] x := by
            rw [hval_n]; rw [pow_succ', hk_r] at hmul_bounds; linarith
          refine ⟨hgt_half.ne', ?_⟩
          rw [ite_eq_right hnot_e1, Function.iterate_succ_apply', negDoublingMap_of_gt hgt_half,
            hval_n, pow_succ', hk_r]
          ring
      · have he1 : Even (n + 1) := by rwa [Nat.even_add_one, Nat.not_even_iff_odd]
        have hnot_en : ¬ Even n := Nat.not_even_iff_odd.mpr ho_n
        rw [ite_eq_right hnot_en] at hval_n
        rcases eq_or_ne (k % 2) 0 with hmod0 | hmod1
        · have hk_eq : k = 2 * q := by omega
          have hk_r : (k : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hk_eq
          have hgt_half : 1 / 2 < negDoublingMap^[n] x := by
            rw [hval_n]; rw [pow_succ', hk_r] at hmul_bounds; linarith
          refine ⟨hgt_half.ne', ?_⟩
          rw [ite_eq_left he1, Function.iterate_succ_apply', negDoublingMap_of_gt hgt_half,
            hval_n, pow_succ', hk_r]
          ring
        · have hk_eq : k = 2 * q + 1 := by omega
          have hk_r : (k : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hk_eq
          have hlt_half : negDoublingMap^[n] x < 1 / 2 := by
            rw [hval_n]; rw [pow_succ', hk_r] at hmul_bounds; linarith
          refine ⟨hlt_half.ne, ?_⟩
          rw [ite_eq_left he1, Function.iterate_succ_apply', negDoublingMap_of_lt hlt_half,
            hval_n, pow_succ', hk_r]
          ring
    refine ⟨fun j hj ↦ ?_, hstep_ne_and_val.2⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjn | rfl
    · exact hne_prev j hjn
    · exact hstep_ne_and_val.1

private def dyadicGoodIdx (N jBad : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | r + 1 => (dyadicGoodIdx N jBad r).biUnion fun k ↦
      ((Finset.range N).erase jBad).image fun j ↦ k * N + j

/-- For every $a \le 1 / 2$ and $d > 1 / 2$, the survivor set $S_{-2}(a, d)$ of the negative
doubling map has Lebesgue measure zero. -/
theorem volume_survivorSet_negDoublingMap_eq_zero {a d : ℝ} (ha : a ≤ 1 / 2) (hd : 1 / 2 < d) :
    MeasureTheory.volume (survivorSet negDoublingMap (1 / 2) a d) = 0 := by
  let d' := min d 1
  have hd'_gt : 1 / 2 < d' := lt_min hd (by norm_num)
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hd'_gt) (by norm_num : (1 / 4 : ℝ) < 1)
  let m := max 1 m₀
  let L := 2 * m
  have hL_ge2 : 2 ≤ L := by dsimp [L, m]; omega
  have hpowL_lt : (1 / 2 : ℝ) ^ L < d' - 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ L = (1 / 4 : ℝ) ^ m := by dsimp [L]; rw [pow_mul]; norm_num
    rw [h1]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 1 m₀)).trans_lt hm₀
  let N := 2 ^ L
  let jBad := 2 ^ (L - 1)
  have hjBad_ge1 : 1 ≤ jBad := Nat.one_le_two_pow
  have hjBad_lt : jBad + 1 < N := by
    have hsplit : N = 2 * jBad := by
      dsimp [N, jBad]; conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    have hjBad_ge2 : 2 ≤ jBad := by
      dsimp [jBad]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  let J : Finset ℕ := (Finset.range N).erase jBad
  have hJ_card : J.card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
  have had : a < d := ha.trans_lt hd
  have hcov : ∀ r : ℕ,
      (dyadicGoodIdx N jBad r).card ≤ (N - 1) ^ r ∧
        (∀ k ∈ dyadicGoodIdx N jBad r, k < 2 ^ (r * L)) ∧
        survivorSet negDoublingMap (1 / 2) a d ⊆ ⋃ k ∈ dyadicGoodIdx N jBad r,
          Icc ((k : ℝ) / (2 : ℝ) ^ (r * L)) (((k : ℝ) + 1) / (2 : ℝ) ^ (r * L)) := by
    intro r
    induction r with
    | zero =>
      refine ⟨by simp [dyadicGoodIdx], by simp [dyadicGoodIdx], fun x hxS ↦ ?_⟩
      rw [survivorSet_def, ite_eq_left had] at hxS
      simpa [dyadicGoodIdx] using hxS.1
    | succ r ih =>
      obtain ⟨hcard_r, hlt_r, hsub_r⟩ := ih
      have hcard_succ : (dyadicGoodIdx N jBad (r + 1)).card ≤ (N - 1) ^ (r + 1) := by
        rw [dyadicGoodIdx]
        calc ((dyadicGoodIdx N jBad r).biUnion _).card
            ≤ ∑ _k ∈ dyadicGoodIdx N jBad r, (N - 1) := by
              refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ ?_)
              exact Finset.card_image_le.trans_eq hJ_card
          _ = (dyadicGoodIdx N jBad r).card * (N - 1) := by simp
          _ ≤ (N - 1) ^ r * (N - 1) := Nat.mul_le_mul_right _ hcard_r
          _ = (N - 1) ^ (r + 1) := (pow_succ (N - 1) r).symm
      have hlt_succ : ∀ k' ∈ dyadicGoodIdx N jBad (r + 1), k' < 2 ^ ((r + 1) * L) := by
        intro k' hk'
        rw [dyadicGoodIdx] at hk'
        obtain ⟨k, hk, hk'_im⟩ := Finset.mem_biUnion.mp hk'
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk'_im
        have hj_lt : j < N := Finset.mem_range.mp (Finset.mem_of_mem_erase hj)
        have hk_lt : k < 2 ^ (r * L) := hlt_r k hk
        rw [Nat.succ_mul, pow_add]
        change k * N + j < 2 ^ (r * L) * N
        calc k * N + j < k * N + N := Nat.add_lt_add_left hj_lt _
          _ = (k + 1) * N := by ring
          _ ≤ 2 ^ (r * L) * N := Nat.mul_le_mul_right N hk_lt
      refine ⟨hcard_succ, hlt_succ, fun x hxS ↦ ?_⟩
      obtain ⟨k, hk, hx_k⟩ := mem_iUnion₂.mp (hsub_r hxS)
      have hk_lt : k < 2 ^ (r * L) := hlt_r k hk
      have hpos_rL : (0 : ℝ) < (2 : ℝ) ^ (r * L) := pow_pos two_pos (r * L)
      have hpos_succ : (0 : ℝ) < (2 : ℝ) ^ ((r + 1) * L) := pow_pos two_pos ((r + 1) * L)
      have hx_not_bad : x ∉ Ioo (((k * N + jBad : ℕ) : ℝ) / (2 : ℝ) ^ ((r + 1) * L))
          ((((k * N + jBad : ℕ) : ℝ) + 1) / (2 : ℝ) ^ ((r + 1) * L)) := by
        intro hx_bad
        have hx_sub_rL : x ∈ Ioo ((k : ℝ) / (2 : ℝ) ^ (r * L))
            (((k : ℝ) + 1) / (2 : ℝ) ^ (r * L)) := by
          have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
          have hpow_split : (2 : ℝ) ^ ((r + 1) * L) = (2 : ℝ) ^ (r * L) * (N : ℝ) := by
            dsimp [N]; rw [Nat.succ_mul, pow_add]; push_cast; rfl
          refine ⟨?_, ?_⟩
          · calc (k : ℝ) / (2 : ℝ) ^ (r * L)
                = ((k : ℝ) * (N : ℝ)) / ((2 : ℝ) ^ (r * L) * (N : ℝ)) := by
                  field_simp [hpos_rL.ne', hN_pos.ne']
              _ < (((k * N + jBad : ℕ) : ℝ)) / (2 : ℝ) ^ ((r + 1) * L) := by
                  rw [hpow_split]; refine div_lt_div_of_pos_right ?_ (mul_pos hpos_rL hN_pos)
                  push_cast; linarith [(by exact_mod_cast hjBad_ge1 : (1 : ℝ) ≤ jBad)]
              _ < x := hx_bad.1
          · calc x < (((k * N + jBad : ℕ) : ℝ) + 1) / (2 : ℝ) ^ ((r + 1) * L) := hx_bad.2
              _ < (((k : ℝ) + 1) * (N : ℝ)) / ((2 : ℝ) ^ (r * L) * (N : ℝ)) := by
                  rw [hpow_split]; refine div_lt_div_of_pos_right ?_ (mul_pos hpos_rL hN_pos)
                  have hjb : (jBad : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hjBad_lt
                  push_cast; linarith
              _ = ((k : ℝ) + 1) / (2 : ℝ) ^ (r * L) := by
                  field_simp [hpos_rL.ne', hN_pos.ne']
        have heven_rL : Even (r * L) := by dsimp [L]; exact ⟨r * m, by ring⟩
        obtain ⟨hne_rL, hval_rL⟩ := negDoublingMap_iterate_on_dyadic (r * L) k hk_lt x hx_sub_rL
        rw [ite_eq_left heven_rL] at hval_rL
        have hcomp_eq : (completedMap negDoublingMap (1 / 2) a d)^[r * L] x =
            negDoublingMap^[r * L] x :=
          iterate_completedMap_eq_of_forall_ne a d x hne_rL
        have hmul_bad : ((k * N + jBad : ℕ) : ℝ) < (2 : ℝ) ^ ((r + 1) * L) * x ∧
            (2 : ℝ) ^ ((r + 1) * L) * x < ((k * N + jBad : ℕ) : ℝ) + 1 :=
          ⟨(div_lt_iff₀' hpos_succ).mp hx_bad.1, (lt_div_iff₀' hpos_succ).mp hx_bad.2⟩
        have hN_eq : (N : ℝ) = (2 : ℝ) ^ L := by dsimp [N]; norm_cast
        have hjBad_div : (jBad : ℝ) / (N : ℝ) = 1 / 2 := by
          have h2 : (N : ℝ) = 2 * (jBad : ℝ) := by
            have : N = 2 * jBad := by
              dsimp [N, jBad]; conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
            exact_mod_cast this
          have hjb_pos : (0 : ℝ) < (jBad : ℝ) := by exact_mod_cast hjBad_ge1
          rw [h2]; field_simp [hjb_pos.ne']
        have h1N : (1 : ℝ) / (N : ℝ) = (1 / 2 : ℝ) ^ L := by
          rw [hN_eq, one_div, ← inv_pow, ← one_div]
        have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_eq]; positivity
        have hscaled : (2 : ℝ) ^ ((r + 1) * L) * x =
            (N : ℝ) * ((2 : ℝ) ^ (r * L) * x) := by
          rw [Nat.succ_mul, pow_add, ← hN_eq]; ring
        have hgt_half : 1 / 2 < negDoublingMap^[r * L] x := by
          rw [hval_rL, ← hjBad_div, div_lt_iff₀' hN_pos]
          have h1 := hmul_bad.1; rw [hscaled] at h1; push_cast at h1; linarith
        have hlt_d : negDoublingMap^[r * L] x < d := by
          have hlt_step :
              negDoublingMap^[r * L] x < (jBad : ℝ) / (N : ℝ) + (1 : ℝ) / (N : ℝ) := by
            rw [hval_rL, ← add_div, lt_div_iff₀' hN_pos]
            have h2 := hmul_bad.2; rw [hscaled] at h2; push_cast at h2; linarith
          rw [hjBad_div, h1N] at hlt_step
          exact (hlt_step.trans (by linarith)).trans_le (min_le_left d 1)
        rw [survivorSet_def, ite_eq_left had] at hxS
        exact hxS.2 (r * L) (hcomp_eq ▸ ⟨ha.trans_lt hgt_half, hlt_d⟩)
      let y := (2 : ℝ) ^ ((r + 1) * L) * x - (k * N : ℕ)
      have hy_bounds : 0 ≤ y ∧ y ≤ (N : ℝ) := by
        have hpow_split : (2 : ℝ) ^ ((r + 1) * L) = (2 : ℝ) ^ (r * L) * (N : ℝ) := by
          dsimp [N]; rw [Nat.succ_mul, pow_add]; push_cast; rfl
        have hx1 := (div_le_iff₀' hpos_rL).mp hx_k.1
        have hx2 := (le_div_iff₀' hpos_rL).mp hx_k.2
        refine ⟨?_, ?_⟩
        · dsimp [y]; rw [hpow_split]; push_cast
          nlinarith [show (0 : ℝ) ≤ N by positivity]
        · dsimp [y]; rw [hpow_split]; push_cast
          nlinarith [show (0 : ℝ) ≤ N by positivity]
      have hy_not : ¬ ((jBad : ℝ) < y ∧ y < (jBad : ℝ) + 1) := by
        rintro ⟨hy1, hy2⟩
        refine hx_not_bad ⟨(div_lt_iff₀' hpos_succ).mpr ?_, (lt_div_iff₀' hpos_succ).mpr ?_⟩
        · dsimp [y] at hy1; push_cast at hy1 ⊢; linarith
        · dsimp [y] at hy2; push_cast at hy2 ⊢; linarith
      obtain ⟨j, hjJ, hj_y⟩ : ∃ j ∈ J, (j : ℝ) ≤ y ∧ y ≤ (j : ℝ) + 1 := by
        rw [not_and_or, not_lt, not_lt] at hy_not
        rcases hy_not with hle_jb | hge_jb1
        · rcases eq_or_lt_of_le hle_jb with hy_eq | hy_lt
          · refine ⟨jBad - 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, ?_⟩
            rw [Nat.cast_sub hjBad_ge1, Nat.cast_one, hy_eq]; exact ⟨by linarith, by linarith⟩
          · let j := ⌊y⌋.toNat
            have hj_nonneg : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy_bounds.1
            have hj_cast : (j : ℝ) = (⌊y⌋ : ℝ) := by
              dsimp [j]; exact_mod_cast Int.toNat_of_nonneg hj_nonneg
            have hj_lt_jb : j < jBad := by
              have : (⌊y⌋ : ℝ) < (jBad : ℝ) := (Int.floor_le y).trans_lt hy_lt
              have : ⌊y⌋ < (jBad : ℤ) := by exact_mod_cast this
              dsimp [j]; omega
            refine ⟨j, Finset.mem_erase.mpr ⟨hj_lt_jb.ne, Finset.mem_range.mpr (by omega)⟩, ?_⟩
            rw [hj_cast]; exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
        · rcases eq_or_lt_of_le hy_bounds.2 with hy_N | hy_lt_N
          · refine ⟨N - 1, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, ?_⟩
            have hN1 : 1 ≤ N := by omega
            rw [Nat.cast_sub hN1, Nat.cast_one, hy_N]; exact ⟨by linarith, by linarith⟩
          · let j := ⌊y⌋.toNat
            have hj_nonneg : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy_bounds.1
            have hj_cast : (j : ℝ) = (⌊y⌋ : ℝ) := by
              dsimp [j]; exact_mod_cast Int.toNat_of_nonneg hj_nonneg
            have hjb1_le : jBad + 1 ≤ j := by
              have : ((jBad + 1 : ℕ) : ℝ) ≤ y := by push_cast; exact hge_jb1
              have : ((jBad + 1 : ℕ) : ℤ) ≤ ⌊y⌋ := Int.le_floor.mpr (by exact_mod_cast this)
              dsimp [j]; omega
            have hj_lt_N : j < N := by
              have : ⌊y⌋ < (N : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hy_lt_N)
              dsimp [j]; omega
            refine ⟨j, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hj_lt_N⟩, ?_⟩
            rw [hj_cast]; exact ⟨Int.floor_le y, (Int.lt_floor_add_one y).le⟩
      refine mem_iUnion₂.mpr ⟨k * N + j, ?_, ?_⟩
      · rw [dyadicGoodIdx]
        exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ hjJ⟩
      · refine ⟨(div_le_iff₀' hpos_succ).mpr ?_, (le_div_iff₀' hpos_succ).mpr ?_⟩
        · have h1 := hj_y.1; dsimp [y] at h1; push_cast at h1 ⊢; linarith
        · have h2 := hj_y.2; dsimp [y] at h2; push_cast at h2 ⊢; linarith
  have hvol_bound : ∀ r : ℕ,
      volume (survivorSet negDoublingMap (1 / 2) a d) ≤
        ENNReal.ofReal ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ r) := by
    intro r
    obtain ⟨hcard_r, _, hsub_r⟩ := hcov r
    have hpos_rL : (0 : ℝ) < (2 : ℝ) ^ (r * L) := pow_pos two_pos (r * L)
    have hN_pow : (N : ℝ) ^ r = (2 : ℝ) ^ (r * L) := by
      dsimp [N]; push_cast; rw [← pow_mul, mul_comm L r]
    calc volume (survivorSet negDoublingMap (1 / 2) a d)
        ≤ volume (⋃ k ∈ dyadicGoodIdx N jBad r,
            Icc ((k : ℝ) / (2 : ℝ) ^ (r * L)) (((k : ℝ) + 1) / (2 : ℝ) ^ (r * L))) :=
          measure_mono hsub_r
      _ ≤ ∑ k ∈ dyadicGoodIdx N jBad r,
            volume (Icc ((k : ℝ) / (2 : ℝ) ^ (r * L)) (((k : ℝ) + 1) / (2 : ℝ) ^ (r * L))) :=
          measure_biUnion_finset_le _ _
      _ = ∑ _k ∈ dyadicGoodIdx N jBad r, ENNReal.ofReal (1 / (2 : ℝ) ^ (r * L)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Real.volume_Icc]
          congr 1; field_simp [hpos_rL.ne']; ring
      _ = ((dyadicGoodIdx N jBad r).card : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ (r * L)) := by
          simp
      _ ≤ (((N - 1) ^ r : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (2 : ℝ) ^ (r * L)) := by
          gcongr
      _ = ENNReal.ofReal ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ r) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          rw [Nat.cast_pow, div_pow, hN_pow, mul_one_div]
  have hratio_nonneg : 0 ≤ ((N - 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
  have hratio_lt : ((N - 1 : ℕ) : ℝ) / (N : ℝ) < 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
    rw [div_lt_one hN_pos, Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have htend : Tendsto (fun r : ℕ ↦ ENNReal.ofReal ((((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ r))
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg
      hratio_lt)
  exact le_antisymm (ge_of_tendsto' htend hvol_bound) _root_.zero_le

/-- Exhaustion of $E(a)$ by the critical singleton $\{1 / 2\}$ and countably many positive-hole
survivor sets $S_{-2}(a, 1 / 2 + 1 / (2(N + 1)))$ for $a \le 1 / 2$. -/
theorem negDoublingBifurcationSet_subset_singleton_union_iUnion {a : ℝ} (ha : a ≤ 1 / 2) :
    negDoublingBifurcationSet a ⊆
      {1 / 2} ∪
        ⋃ N : ℕ, survivorSet negDoublingMap (1 / 2) a (1 / 2 + 1 / (2 * ((N : ℝ) + 1))) := by
  rw [negDoublingBifurcationSet_eq_self_survivorSet ha]
  rintro b ⟨hb, hbS⟩
  rcases hb.1.eq_or_lt with hhalf | hgt_half
  · exact Or.inl hhalf.symm
  · right
    have hgap : 0 < b - 1 / 2 := sub_pos.mpr hgt_half
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * (b - 1 / 2)))
    let dN : ℝ := 1 / 2 + 1 / (2 * ((N : ℝ) + 1))
    have hdN_gt : 1 / 2 < dN := by
      dsimp [dN]; linarith [show (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) by positivity]
    have hdN_lt_b : dN < b := by
      have hposN : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
      have h1 : 1 / (2 * ((N : ℝ) + 1)) < b - 1 / 2 := by
        rw [div_lt_iff₀ hposN]
        have h2 : 1 < (N : ℝ) * (2 * (b - 1 / 2)) := (div_lt_iff₀ (by positivity)).mp hN
        nlinarith
      dsimp [dN]; linarith
    exact mem_iUnion.mpr ⟨N, survivorSet_anti_right negDoublingMap hdN_gt.le hdN_lt_b.le hbS⟩

/-- For every fixed left endpoint $a \le 1 / 2$, the negative-doubling right-boundary bifurcation
set $E(a)$ is a Lebesgue null set. -/
theorem volume_negDoublingBifurcationSet_eq_zero {a : ℝ} (ha : a ≤ 1 / 2) :
    MeasureTheory.volume (negDoublingBifurcationSet a) = 0 := by
  refine measure_mono_null (negDoublingBifurcationSet_subset_singleton_union_iUnion ha) ?_
  refine measure_union_null Real.volume_singleton (measure_iUnion_null fun N ↦ ?_)
  exact volume_survivorSet_negDoublingMap_eq_zero ha
    (by linarith [show (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) by positivity])

/-- For every fixed left endpoint $a \le 1 / 2$, the negative-doubling right-boundary entropy
bifurcation set $B(a)$ is a Lebesgue null set. -/
theorem volume_negDoublingEntropyBifurcationSet_eq_zero {a : ℝ} (ha : a ≤ 1 / 2) :
    MeasureTheory.volume (negDoublingEntropyBifurcationSet a) = 0 :=
  measure_mono_null (negDoublingEntropyBifurcationSet_subset_negDoublingBifurcationSet ha)
    (volume_negDoublingBifurcationSet_eq_zero ha)

/-- Specialization of `PullbackNullCondition` to the negative doubling map itself for
$a \in (0, 1 / 2]$. -/
theorem pullbackNullCondition_negDoublingMap {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) (1 / 2)) :
    PullbackNullCondition negDoublingMap (1 / 2) a := by
  rw [pullbackNullCondition_iff,
    piNegTwo_lowerItinerary_negDoublingMap ⟨ha.1.le, ha.2.trans (by norm_num)⟩]
  refine measure_mono_null (fun b ⟨hb, hmem⟩ ↦ ?_) (volume_negDoublingBifurcationSet_eq_zero ha.2)
  rwa [paramTransfer_negDoublingMap ⟨by linarith [hb.1], hb.2.le⟩] at hmem

end Papers.arxiv_2610_03327
