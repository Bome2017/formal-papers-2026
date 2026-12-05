module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esty Kelman, Uri Meir, Kai Zhe Zheng,
   "Optimal Testing of Reed-Muller Codes with an Online Adversary", arXiv:2605.22813,
   https://arxiv.org/abs/2605.22813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_22813.Defs
public import Papers.arxiv_2605_22813.Grassmannian
public import Papers.arxiv_2605_22813.HyperplaneAgreement
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consistency Graph Analysis and the Hyperplane Agreement Lemma (Section 3.2)

This file completes Section 3 of Kelman–Meir–Zheng (*Optimal Testing of Reed-Muller Codes with an
Online Adversary*, `arXiv:2605.22813`, `main.tex:514-528, 651-832`):

## Main definitions
* `evalOnSubspace`: lifts a local function `g : (Fin k → F) → F` back to `Fin n → F` on a subspace
  `W : LinearSubspaceK F n k` (and `0` outside `W`).
* `consistencyGraph`: the Raz–Safra consistency graph $G$ on hyperplanes $W_1, \dots, W_M$ with
  local codewords $f_1, \dots, f_M \in \mathcal{C}_{n-1}$, where $(i, j) \in E$ iff $i \neq j$ and
  $f_i|_{W_i \cap W_j} = f_j|_{W_i \cap W_j}$.

## Main results
* `consistencyGraph_many_edges`: **Lemma 3.5** (`lm: many edges`, `main.tex:675-712`) — the
  consistency graph has at least $0.4 M^2$ edges.
* `consistencyGraph_nonTransitivity_le`: **Lemma 3.6** (`lm: bound beta`, `main.tex:714-747`) —
  the non-transitivity satisfies $\beta(G) \le 1/100$.
* `hyperplane_agreement_lemma`: **Lemma 3.1** (`lm: hyperplane general`, `main.tex:514-518`,
  `749-832`) — if $f|_{W}$ is $\varepsilon$-close to $\mathcal{C}_{n-1}$ on at least
  $\max\{10^5 q^4/\varepsilon, 20 q^t/c(\varepsilon)\}$ distinct hyperplanes, then $f$ is
  $4\varepsilon$-close to $\mathcal{C}_n$.
-/

public section

namespace Papers.arxiv_2605_22813

open Finset Submodule

section ConsistencyHelpers

variable {F : Type*} [Field F] [Fintype F]

/-- Lift a local function `g : (Fin k → F) → F` on a linear `k`-subspace `W` to a function on
`Fin n → F` (taking value `0` outside `W`). -/
noncomputable def evalOnSubspace {n k : ℕ} (W : LinearSubspaceK F n k)
    (g : (Fin k → F) → F) (x : Fin n → F) : F :=
  let _ : Decidable (x ∈ W.1) := Classical.dec _
  if hx : x ∈ W.1 then g ((linearParam W).symm ⟨x, hx⟩) else 0

omit [Fintype F] in
theorem evalOnSubspace_linearEmbed {n k : ℕ} (W : LinearSubspaceK F n k)
    (g : (Fin k → F) → F) (z : Fin k → F) :
    evalOnSubspace W g (linearEmbed W z) = g z := by
  unfold evalOnSubspace
  have hmem : linearEmbed W z ∈ W.1 := by rw [linearEmbed_apply]; exact (linearParam W z).2
  simp only [hmem, ↓reduceDIte]
  congr 1
  apply (linearParam W).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact linearEmbed_apply W z

omit [Fintype F] in
theorem restrictLinear_evalOnSubspace {n k : ℕ} (W : LinearSubspaceK F n k)
    (g : (Fin k → F) → F) :
    restrictLinear (evalOnSubspace W g) W = g := by
  ext z
  rw [restrictLinear_apply, evalOnSubspace_linearEmbed]

omit [Fintype F] in
theorem restrictLinear_evalOnSubspace_mem {n k m : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) {W : LinearSubspaceK F n k} {U : LinearSubspaceK F n m}
    (hUW : U.1 ≤ W.1) {g : (Fin k → F) → F} (hg : g ∈ restrictedFamily C k) :
    restrictLinear (evalOnSubspace W g) U ∈ restrictedFamily C m := by
  have hgW : restrictLinear (evalOnSubspace W g) W ∈ restrictedFamily C k := by
    rwa [restrictLinear_evalOnSubspace]
  obtain ⟨h, hh, hagree⟩ := (restrictLinear_mem_restrictedFamily_iff hC _ W).mp hgW
  exact (restrictLinear_mem_restrictedFamily_iff hC _ U).mpr ⟨h, hh, fun x hx ↦ hagree x (hUW hx)⟩

omit [Fintype F] in
/-- Pull a submodule `V ≤ W` of dimension `m` back to `Fin k → F` via `linearParam W`. -/
private noncomputable def pullSubspace {n k m : ℕ} (W : LinearSubspaceK F n k)
    (V : Submodule F (Fin n → F)) (hVW : V ≤ W.1) (hm : Module.finrank F V = m) :
    LinearSubspaceK F k m :=
  ⟨(V.comap W.1.subtype).map (linearParam W).symm.toLinearMap, by
    rw [LinearEquiv.finrank_map_eq]
    have hmap : (V.comap W.1.subtype).map W.1.subtype = V := by
      rw [Submodule.map_comap_eq_of_le]; simpa [Submodule.range_subtype] using hVW
    have hinj : Function.Injective (W.1.subtype.domRestrict (V.comap W.1.subtype)) :=
      fun a b h ↦ Subtype.ext (W.1.injective_subtype (by simpa using h))
    have hrange : LinearMap.range (W.1.subtype.domRestrict (V.comap W.1.subtype)) =
        (V.comap W.1.subtype).map W.1.subtype := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
        Subtype.exists, exists_prop]
    have hfr := LinearMap.finrank_range_of_inj hinj
    rw [hrange, hmap, hm] at hfr
    exact hfr.symm⟩

omit [Fintype F] in
/-- Push a submodule `V'` of `Fin k → F` forward to `Fin n → F` via `linearEmbed W`. -/
private noncomputable def pushSubspace {n k m : ℕ} (W : LinearSubspaceK F n k)
    (V' : LinearSubspaceK F k m) : LinearSubspaceK F n m :=
  ⟨V'.1.map (linearEmbed W), by
    have hinj : Function.Injective ((linearEmbed W).domRestrict V'.1) :=
      fun a b h ↦ Subtype.ext (linearEmbed_injective W (by simpa using h))
    have hrange : LinearMap.range ((linearEmbed W).domRestrict V'.1) =
        V'.1.map (linearEmbed W) := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mem_map,
        Subtype.exists, exists_prop]
    have hfr := LinearMap.finrank_range_of_inj hinj
    rw [hrange] at hfr
    rw [hfr, V'.2]⟩

omit [Fintype F] in
private theorem pushSubspace_pullSubspace {n k m : ℕ} (W : LinearSubspaceK F n k)
    (V : Submodule F (Fin n → F)) (hVW : V ≤ W.1) (hm : Module.finrank F V = m) :
    (pushSubspace W (pullSubspace W V hVW hm)).1 = V := by
  ext x
  simp only [pushSubspace, pullSubspace, Submodule.mem_map, Submodule.mem_comap,
    linearEmbed_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype]
  constructor
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
  · intro hx
    exact ⟨(linearParam W).symm ⟨x, hVW hx⟩, ⟨⟨x, hVW hx⟩, hx, rfl⟩, by simp⟩

omit [Fintype F] in
private theorem mem_pullSubspace_iff {n k m : ℕ} (W : LinearSubspaceK F n k)
    (V : Submodule F (Fin n → F)) (hVW : V ≤ W.1) (hm : Module.finrank F V = m) (z : Fin k → F) :
    z ∈ (pullSubspace W V hVW hm).1 ↔ linearEmbed W z ∈ V := by
  simp only [pullSubspace, Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    Submodule.coe_subtype, linearEmbed_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro hz; exact ⟨linearParam W z, hz, by simp⟩

omit [Fintype F] in
private theorem finrank_inf_hyperplanes' {n : ℕ} (H₁ H₂ : LinearSubspaceK F n (n - 1))
    (hne : H₁ ≠ H₂) : Module.finrank F (H₁.1 ⊓ H₂.1 : Submodule F (Fin n → F)) = n - 2 := by
  have hsup : H₁.1 ⊔ H₂.1 = ⊤ := by
    by_contra hne_top
    have hlt : Module.finrank F (H₁.1 ⊔ H₂.1 : Submodule F (Fin n → F)) < n := by
      have hle := Submodule.finrank_lt hne_top
      rwa [Module.finrank_pi, Fintype.card_fin] at hle
    have hge : n - 1 ≤ Module.finrank F (H₁.1 ⊔ H₂.1 : Submodule F (Fin n → F)) := by
      calc n - 1 = Module.finrank F H₁.1 := H₁.2.symm
        _ ≤ Module.finrank F (H₁.1 ⊔ H₂.1 : Submodule F (Fin n → F)) :=
            Submodule.finrank_mono le_sup_left
    have heq1 : H₁.1 = H₁.1 ⊔ H₂.1 :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by rw [H₁.2]; omega)
    have heq2 : H₂.1 = H₁.1 ⊔ H₂.1 :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [H₂.2]; omega)
    exact hne (Subtype.ext (heq1.trans heq2.symm))
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq H₁.1 H₂.1
  rw [hsup, finrank_top, Module.finrank_pi, Fintype.card_fin, H₁.2, H₂.2] at hadd
  omega

omit [Fintype F] in
private theorem finrank_inf_codim_two_hyperplane {n : ℕ} (hn : 2 ≤ n)
    (U : LinearSubspaceK F n (n - 2)) (H : LinearSubspaceK F n (n - 1))
    (hnot : ¬ U.1 ≤ H.1) :
    3 ≤ n ∧ Module.finrank F (U.1 ⊓ H.1 : Submodule F (Fin n → F)) = n - 3 := by
  have hn3 : 3 ≤ n := by
    by_contra hlt
    have hn2 : n = 2 := by omega
    have hU0 : Module.finrank F U.1 = 0 := by rw [U.2]; omega
    have hUbot : U.1 = ⊥ := Submodule.finrank_eq_zero.mp hU0
    exact hnot (hUbot ▸ bot_le)
  have hsup : U.1 ⊔ H.1 = ⊤ := by
    by_contra hne_top
    have hlt : Module.finrank F (U.1 ⊔ H.1 : Submodule F (Fin n → F)) < n := by
      have hle := Submodule.finrank_lt hne_top
      rwa [Module.finrank_pi, Fintype.card_fin] at hle
    have hge : n - 1 ≤ Module.finrank F (U.1 ⊔ H.1 : Submodule F (Fin n → F)) := by
      calc n - 1 = Module.finrank F H.1 := H.2.symm
        _ ≤ Module.finrank F (U.1 ⊔ H.1 : Submodule F (Fin n → F)) :=
            Submodule.finrank_mono le_sup_right
    have heq : H.1 = U.1 ⊔ H.1 :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (by rw [H.2]; omega)
    exact hnot (heq ▸ le_sup_left)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U.1 H.1
  rw [hsup, finrank_top, Module.finrank_pi, Fintype.card_fin, U.2, H.2] at hadd
  exact ⟨hn3, by omega⟩

/-- If `0 < codeMinDist C`, then `C` is nontrivial (hence nonempty) and `codeMinDist C ≤ 1`. -/
private theorem codeMinDist_pos_implies {n : ℕ} {C : Set ((Fin n → F) → F)}
    (hpos : 0 < codeMinDist C) : C.Nontrivial ∧ codeMinDist C ≤ 1 :=
  let hnt := nontrivial_of_codeMinDist_pos hpos
  ⟨hnt, codeMinDist_le_one hnt⟩

/-- Counting disagrees inside a pulled-back subspace equals `hammingDist` on the ambient
intersection `U`. -/
private theorem card_filter_pullSubspace_eq_hammingDist {n k m : ℕ}
    (W : LinearSubspaceK F n k) (U : LinearSubspaceK F n m) (hUW : U.1 ≤ W.1)
    (f : (Fin n → F) → F) (g : (Fin k → F) → F) :
    let _ : DecidablePred (fun z : Fin k → F ↦ z ∈ (pullSubspace W U.1 hUW U.2).1) :=
      Classical.decPred _
    let _ : DecidableEq F := Classical.decEq F
    ((Finset.univ.filter fun z : Fin k → F ↦ g z ≠ restrictLinear f W z).filter
        fun z : Fin k → F ↦ z ∈ (pullSubspace W U.1 hUW U.2).1).card =
      hammingDist (restrictLinear (evalOnSubspace W g) U) (restrictLinear f U) := by
  classical
  intro _ _
  simp only [hammingDist]
  refine Finset.card_bij
    (fun z hz ↦ (linearParam U).symm ⟨linearEmbed W z,
      (mem_pullSubspace_iff W U.1 hUW U.2 z).mp (Finset.mem_filter.mp hz).2⟩)
    (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_) ?_
  · have hz1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    have hzU : linearEmbed W z ∈ U.1 :=
      (mem_pullSubspace_iff W U.1 hUW U.2 z).mp (Finset.mem_filter.mp hz).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hemb : linearEmbed U ((linearParam U).symm ⟨linearEmbed W z, hzU⟩) = linearEmbed W z := by
      simp [linearEmbed_apply]
    rw [restrictLinear_apply, restrictLinear_apply, hemb, evalOnSubspace_linearEmbed]
    simpa [restrictLinear_apply] using hz1
  · have h1 := congrArg (linearEmbed U) h
    have hz1U : linearEmbed W z₁ ∈ U.1 :=
      (mem_pullSubspace_iff W U.1 hUW U.2 z₁).mp (Finset.mem_filter.mp hz₁).2
    have hz2U : linearEmbed W z₂ ∈ U.1 :=
      (mem_pullSubspace_iff W U.1 hUW U.2 z₂).mp (Finset.mem_filter.mp hz₂).2
    simp only [linearEmbed_apply, LinearEquiv.apply_symm_apply] at h1
    exact linearEmbed_injective W (by simpa [linearEmbed_apply] using h1)
  · intro y hy
    have hyW : linearEmbed U y ∈ W.1 := hUW (by rw [linearEmbed_apply]; exact (linearParam U y).2)
    let z : Fin k → F := (linearParam W).symm ⟨linearEmbed U y, hyW⟩
    have hzeq : linearEmbed W z = linearEmbed U y := by simp [z, linearEmbed_apply]
    have hzU : z ∈ (pullSubspace W U.1 hUW U.2).1 := by
      rw [mem_pullSubspace_iff, hzeq, linearEmbed_apply]; exact (linearParam U y).2
    have hy_ne := (Finset.mem_filter.mp hy).2
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hzU⟩, ?_⟩
    · rw [restrictLinear_apply, hzeq]
      rw [restrictLinear_apply, restrictLinear_apply, ← hzeq, evalOnSubspace_linearEmbed, hzeq]
        at hy_ne
      exact hy_ne
    · apply (linearParam U).injective
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      simpa [linearEmbed_apply] using hzeq

/-- **Consistency Graph** (`main.tex:659-663`): on `Fin M` indexing distinct hyperplanes
`W : Fin M → LinearSubspaceK F n (n - 1)` and local functions `g i : (Fin (n - 1) → F) → F`,
distinct vertices `i ≠ j` are adjacent iff `evalOnSubspace (W i) (g i)` and
`evalOnSubspace (W j) (g j)` agree on `W i ∩ W j`. -/
noncomputable def consistencyGraph {n M : ℕ}
    (W : Fin M → LinearSubspaceK F n (n - 1))
    (g : Fin M → (Fin (n - 1) → F) → F) : SimpleGraph (Fin M) where
  Adj i j := i ≠ j ∧
    ∀ x : Fin n → F, x ∈ (W i).1 → x ∈ (W j).1 →
      evalOnSubspace (W i) (g i) x = evalOnSubspace (W j) (g j) x
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun x hxj hxi ↦ (h x hxi hxj).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

end ConsistencyHelpers

section ConsistencyGraphBounds

variable {F : Type*} [Field F] [Fintype F]

/-- **Lemma 3.5** (`lm: many edges`, `main.tex:675-712`):
The consistency graph on `M ≥ 10^5 q^4 / ε` distinct hyperplanes where `f|_{W_i}` is `ε`-close to
`g_i ∈ C_{n-1}` (with `ε < δ_0 / 6`) has at least `0.4 M^2` edges. -/
theorem consistencyGraph_many_edges {n M : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hn : 2 ≤ n)
    (W : Fin M → LinearSubspaceK F n (n - 1)) (hWinj : Function.Injective W)
    (f : (Fin n → F) → F) (g : Fin M → (Fin (n - 1) → F) → F)
    (hg_mem : ∀ i, g i ∈ restrictedFamily C (n - 1))
    {δ₀ ε : ℝ} (hδ₀ : δ₀ ≤ codeMinDist (restrictedFamily C (n - 2)))
    (hε_pos : 0 < ε) (hε_lt : ε < δ₀ / 6)
    (hclose : ∀ i, relHammingDist (g i) (restrictLinear f (W i)) ≤ ε)
    (hM : 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 / ε ≤ (M : ℝ)) :
    let _ : DecidableRel (consistencyGraph W g).Adj := Classical.decRel _
    (0.4 : ℝ) * (M : ℝ) ^ 2 ≤ ((consistencyGraph W g).edgeFinset.card : ℝ) := by
  classical
  intro _
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hδ₀_pos : 0 < δ₀ := by linarith
  have hcd_le1 : codeMinDist (restrictedFamily C (n - 2)) ≤ 1 :=
    (codeMinDist_pos_implies (lt_of_lt_of_le hδ₀_pos hδ₀)).2
  have hδ₀_le1 : δ₀ ≤ 1 := hδ₀.trans hcd_le1
  have hε_lt1 : ε < 1 := by linarith
  have hM_ge : (10 ^ 5 : ℝ) * q ^ 4 ≤ (M : ℝ) * ε := (div_le_iff₀ hε_pos).mp hM
  -- Fix `i : Fin M`; define the bad partner set `badIdx i` of `j ≠ i` where `S_i` has density
  -- `≥ 3ε` inside `W_i ∩ W_j`.
  let badIdx (i : Fin M) : Finset (Fin M) :=
    Finset.univ.filter fun j : Fin M ↦
      ∃ hne : j ≠ i,
        3 * ε ≤ relHammingDist
          (restrictLinear (evalOnSubspace (W i) (g i))
            ⟨(W i).1 ⊓ (W j).1, finrank_inf_hyperplanes' (W i) (W j) (fun h ↦ hne (hWinj h).symm)⟩)
          (restrictLinear f
            ⟨(W i).1 ⊓ (W j).1, finrank_inf_hyperplanes' (W i) (W j) (fun h ↦ hne (hWinj h).symm)⟩)
  -- Bound `|(badIdx i)| ≤ 8 q^3 / ε` for each `i : Fin M` using Lemma 3.2 inside `W_i`.
  have hbad_bound : ∀ i : Fin M, ((badIdx i).card : ℝ) ≤ 8 * q ^ 3 / ε := by
    intro i
    let S_i : Finset (Fin (n - 1) → F) :=
      Finset.univ.filter fun z : Fin (n - 1) → F ↦ g i z ≠ restrictLinear f (W i) z
    have hμSi : uniformMeasure S_i ≤ ε := by
      have h1 : uniformMeasure S_i = relHammingDist (g i) (restrictLinear f (W i)) := by
        rw [uniformMeasure_eq, relHammingDist_eq_div]
        congr 2
      rw [h1]
      exact hclose i
    -- Map each `j ∈ badIdx i` to the hyperplane `H_ij = pullSubspace (W i) (W i ∩ W j)` in
    -- `F^{n-1}`.
    have hne_of_mem : ∀ j ∈ badIdx i, j ≠ i := fun j hj ↦ (Finset.mem_filter.mp hj).2.1
    let toHyp : {j : Fin M // j ∈ badIdx i} → LinearSubspaceK F (n - 1) ((n - 1) - 1) :=
      fun ⟨j, hj⟩ ↦
        have hne : W i ≠ W j := fun h ↦ hne_of_mem j hj (hWinj h).symm
        pullSubspace (W i) ((W i).1 ⊓ (W j).1) inf_le_left
          (by rw [finrank_inf_hyperplanes' (W i) (W j) hne]; omega)
    let W' : Finset (LinearSubspaceK F (n - 1) ((n - 1) - 1)) := (badIdx i).attach.image toHyp
    -- Step 1: `|W'| ≤ 8 q / ε`
    have hW'_le : (W'.card : ℝ) ≤ 8 * q / ε := by
      by_cases hW'ne : W'.Nonempty
      · have hM'pos : (0 : ℝ) < (W'.card : ℝ) := Nat.cast_pos.mpr hW'ne.card_pos
        have hν_ge : 3 * ε ≤ samplingMeasure W' S_i := by
          rw [samplingMeasure_eq_avg]
          have hterm : ∀ H ∈ W',
              3 * ε * q ^ ((n - 1) - 1) ≤ ((S_i.filter fun z ↦ z ∈ H.1).card : ℝ) := by
            intro H hH
            obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp hH
            obtain ⟨hne, h3ε⟩ := (Finset.mem_filter.mp hj).2
            have hneW : W i ≠ W j := fun h ↦ hne (hWinj h).symm
            let U : LinearSubspaceK F n (n - 2) :=
              ⟨(W i).1 ⊓ (W j).1, finrank_inf_hyperplanes' (W i) (W j) hneW⟩
            have hcard_eq : (S_i.filter fun z ↦ z ∈ (toHyp ⟨j, hj⟩).1).card =
                hammingDist (restrictLinear (evalOnSubspace (W i) (g i)) U)
                  (restrictLinear f U) := by
              have hc := card_filter_pullSubspace_eq_hammingDist (W i) U inf_le_left f (g i)
              convert hc using 2
            change 3 * ε ≤ relHammingDist (restrictLinear (evalOnSubspace (W i) (g i)) U)
              (restrictLinear f U) at h3ε
            rw [relHammingDist_eq_div] at h3ε
            have hpow_eq : q ^ ((n - 1) - 1) = q ^ (n - 2) := rfl
            rw [hpow_eq, hcard_eq]
            have hqn2 : (0 : ℝ) < q ^ (n - 2) := pow_pos hqpos (n - 2)
            exact (le_div_iff₀ hqn2).mp h3ε
          have hsum_ge : (W'.card : ℝ) * (3 * ε * q ^ ((n - 1) - 1)) ≤
              ∑ H ∈ W', ((S_i.filter fun z ↦ z ∈ H.1).card : ℝ) := by
            calc
              (W'.card : ℝ) * (3 * ε * q ^ ((n - 1) - 1))
                = ∑ _H ∈ W', (3 * ε * q ^ ((n - 1) - 1)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ H ∈ W', ((S_i.filter fun z ↦ z ∈ H.1).card : ℝ) :=
                  Finset.sum_le_sum hterm
          have hden_pos : (0 : ℝ) < (W'.card : ℝ) * q ^ ((n - 1) - 1) :=
            mul_pos hM'pos (pow_pos hqpos _)
          rw [le_div_iff₀ hden_pos]
          linarith
        have hsamp := (hyperplane_sampling_lemma (by omega : 1 ≤ n - 1) W' hW'ne S_i).2
        have hcomb : ε ≤ 8 * q / (W'.card : ℝ) := by linarith
        exact (le_div_iff₀ hε_pos).mpr (by have := (le_div_iff₀ hM'pos).mp hcomb; linarith)
      · rw [Finset.not_nonempty_iff_eq_empty] at hW'ne
        rw [hW'ne, Finset.card_empty, Nat.cast_zero]
        exact div_nonneg (by positivity) hε_pos.le
    -- Step 2: each fiber of `toHyp` has size `≤ q^2` (by `card_hyperplanes_containing_codim_two`)
    have hfib_le : ∀ H ∈ W',
        (((badIdx i).attach.filter fun p ↦ toHyp p = H).card : ℝ) ≤ q ^ 2 := by
      intro H _
      let V : LinearSubspaceK F n (n - 2) :=
        ⟨(pushSubspace (W i) H).1, by rw [(pushSubspace (W i) H).2]; omega⟩
      let _ : Fintype (LinearSubspaceK F n (n - 1)) := fintypeLinearSubspaceK F n (n - 1)
      have hcard_le : ((badIdx i).attach.filter fun p ↦ toHyp p = H).card ≤
          (Finset.univ.filter fun K : LinearSubspaceK F n (n - 1) ↦ V.1 ≤ K.1).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ W p.1) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
        · have hEq : toHyp p = H := (Finset.mem_filter.mp hp).2
          have hne : W i ≠ W p.1 := fun h ↦ hne_of_mem p.1 p.2 (hWinj h).symm
          have hpush : V.1 = (W i).1 ⊓ (W p.1).1 := by
            change (pushSubspace (W i) H).1 = (W i).1 ⊓ (W p.1).1
            rw [← hEq]
            exact pushSubspace_pullSubspace (W i) ((W i).1 ⊓ (W p.1).1) inf_le_left _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hpush]
          exact inf_le_right
        · exact Subtype.ext (hWinj h)
      have hcod2 := card_hyperplanes_containing_codim_two (F := F) hn V
      exact (Nat.cast_le.mpr hcard_le).trans (by convert hcod2)
    have hbad_sum : ((badIdx i).card : ℝ) =
        ∑ H ∈ W', (((badIdx i).attach.filter fun p ↦ toHyp p = H).card : ℝ) := by
      have hnat : (badIdx i).card =
          ∑ H ∈ W', ((badIdx i).attach.filter fun p ↦ toHyp p = H).card := by
        rw [← Finset.card_attach (s := badIdx i)]
        exact Finset.card_eq_sum_card_image toHyp (badIdx i).attach
      exact_mod_cast hnat
    calc
      ((badIdx i).card : ℝ)
        = ∑ H ∈ W', (((badIdx i).attach.filter fun p ↦ toHyp p = H).card : ℝ) := hbad_sum
      _ ≤ ∑ _H ∈ W', q ^ 2 := Finset.sum_le_sum hfib_le
      _ = (W'.card : ℝ) * q ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * q / ε) * q ^ 2 := mul_le_mul_of_nonneg_right hW'_le (sq_nonneg q)
      _ = 8 * q ^ 3 / ε := by ring
  -- Any pair `(i, j)` with `i ≠ j`, `j ∉ badIdx i`, `i ∉ badIdx j` is adjacent in
  -- `consistencyGraph`
  have hadj_of_good : ∀ i j : Fin M, i ≠ j → j ∉ badIdx i → i ∉ badIdx j →
      (consistencyGraph W g).Adj i j := by
    intro i j hne hj hi
    refine ⟨hne, fun x hxi hxj ↦ ?_⟩
    have hneW : W i ≠ W j := fun h ↦ hne (hWinj h)
    let U : LinearSubspaceK F n (n - 2) :=
      ⟨(W i).1 ⊓ (W j).1, finrank_inf_hyperplanes' (W i) (W j) hneW⟩
    have hlt_i : relHammingDist (restrictLinear (evalOnSubspace (W i) (g i)) U)
        (restrictLinear f U) < 3 * ε := by
      by_contra hge
      push Not at hge
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hge⟩)
    have hlt_j : relHammingDist (restrictLinear (evalOnSubspace (W j) (g j)) U)
        (restrictLinear f U) < 3 * ε := by
      by_contra hge
      push Not at hge
      let U' : LinearSubspaceK F n (n - 2) :=
        ⟨(W j).1 ⊓ (W i).1, finrank_inf_hyperplanes' (W j) (W i) hneW.symm⟩
      have hUeq : U' = U := Subtype.ext (inf_comm (W j).1 (W i).1)
      have hge' : 3 * ε ≤ relHammingDist (restrictLinear (evalOnSubspace (W j) (g j)) U')
          (restrictLinear f U') := by rw [hUeq]; exact hge
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hge'⟩)
    have hmem_i : restrictLinear (evalOnSubspace (W i) (g i)) U ∈ restrictedFamily C (n - 2) :=
      restrictLinear_evalOnSubspace_mem hC inf_le_left (hg_mem i)
    have hmem_j : restrictLinear (evalOnSubspace (W j) (g j)) U ∈ restrictedFamily C (n - 2) :=
      restrictLinear_evalOnSubspace_mem hC inf_le_right (hg_mem j)
    have hdist_lt : relHammingDist (restrictLinear (evalOnSubspace (W i) (g i)) U)
        (restrictLinear (evalOnSubspace (W j) (g j)) U) < δ₀ := by
      have htri := relHammingDist_triangle (restrictLinear (evalOnSubspace (W i) (g i)) U)
        (restrictLinear f U) (restrictLinear (evalOnSubspace (W j) (g j)) U)
      rw [relHammingDist_comm (restrictLinear f U)] at htri
      linarith
    have heq_U : restrictLinear (evalOnSubspace (W i) (g i)) U =
        restrictLinear (evalOnSubspace (W j) (g j)) U := by
      by_contra hne_fn
      have hge := hδ₀.trans (codeMinDist_le hmem_i hmem_j hne_fn)
      linarith
    have hxU : x ∈ U.1 := ⟨hxi, hxj⟩
    let y : Fin (n - 2) → F := (linearParam U).symm ⟨x, hxU⟩
    have hy : linearEmbed U y = x := by simp [y, linearEmbed_apply]
    have hval := congrFun heq_U y
    simpa [restrictLinear_apply, hy] using hval
  -- Count ordered non-adjacent pairs: at most `M + 2 * ∑ i, (badIdx i).card`
  let G := consistencyGraph W g
  have hsum_deg : ((M : ℝ) ^ 2) - (M : ℝ) - 2 * ∑ i : Fin M, ((badIdx i).card : ℝ) ≤
      ∑ i : Fin M, (G.degree i : ℝ) := by
    have hpair_sub : (Finset.univ.filter fun p : Fin M × Fin M ↦ ¬ G.Adj p.1 p.2) ⊆
        (Finset.univ.image fun i : Fin M ↦ (i, i)) ∪
        ((Finset.univ.biUnion fun i : Fin M ↦ (badIdx i).image fun j ↦ (i, j)) ∪
         (Finset.univ.biUnion fun j : Fin M ↦ (badIdx j).image fun i ↦ (i, j))) := by
      rintro ⟨i, j⟩ hp
      have hnadj : ¬ G.Adj i j := (Finset.mem_filter.mp hp).2
      by_cases hij : i = j
      · subst hij; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · refine Finset.mem_union_right _ ?_
        by_cases hj : j ∈ badIdx i
        · exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩)
        · by_cases hi : i ∈ badIdx j
          · exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩)
          · exact False.elim (hnadj (hadj_of_good i j hij hj hi))
    have hnon_card : (Finset.univ.filter fun p : Fin M × Fin M ↦ ¬ G.Adj p.1 p.2).card ≤
        M + 2 * ∑ i : Fin M, (badIdx i).card := by
      have h1 := Finset.card_le_card hpair_sub
      have h2 := Finset.card_union_le
        (Finset.univ.image fun i : Fin M ↦ (i, i))
        ((Finset.univ.biUnion fun i : Fin M ↦ (badIdx i).image fun j ↦ (i, j)) ∪
         (Finset.univ.biUnion fun j : Fin M ↦ (badIdx j).image fun i ↦ (i, j)))
      have h3 := Finset.card_union_le
        (Finset.univ.biUnion fun i : Fin M ↦ (badIdx i).image fun j ↦ (i, j))
        (Finset.univ.biUnion fun j : Fin M ↦ (badIdx j).image fun i ↦ (i, j))
      have hdiag : (Finset.univ.image fun i : Fin M ↦ (i, i)).card ≤ M :=
        Finset.card_image_le.trans (by simp)
      have hb1 : (Finset.univ.biUnion fun i : Fin M ↦ (badIdx i).image fun j ↦ (i, j)).card ≤
          ∑ i : Fin M, (badIdx i).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      have hb2 : (Finset.univ.biUnion fun j : Fin M ↦ (badIdx j).image fun i ↦ (i, j)).card ≤
          ∑ j : Fin M, (badIdx j).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      omega
    have hadj_card : (Finset.univ.filter fun p : Fin M × Fin M ↦ G.Adj p.1 p.2).card =
        ∑ i : Fin M, G.degree i := by
      have h1 : (Finset.univ.filter fun p : Fin M × Fin M ↦ G.Adj p.1 p.2).card =
          ∑ i : Fin M, (Finset.univ.filter fun j : Fin M ↦ G.Adj i j).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext j; simp [SimpleGraph.mem_neighborFinset]
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin M × Fin M))) (p := fun p ↦ G.Adj p.1 p.2)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hadj_card] at htot
    have hcast_tot : (∑ i : Fin M, (G.degree i : ℝ)) +
        ((Finset.univ.filter fun p : Fin M × Fin M ↦ ¬ G.Adj p.1 p.2).card : ℝ) = (M : ℝ) ^ 2 := by
      have : ((∑ i : Fin M, G.degree i) +
          (Finset.univ.filter fun p : Fin M × Fin M ↦ ¬ G.Adj p.1 p.2).card : ℝ) =
          ((M * M : ℕ) : ℝ) := by exact_mod_cast htot
      push_cast at this
      linarith [sq (M : ℝ)]
    have hcast_non : ((Finset.univ.filter fun p : Fin M × Fin M ↦ ¬ G.Adj p.1 p.2).card : ℝ) ≤
        (M : ℝ) + 2 * ∑ i : Fin M, ((badIdx i).card : ℝ) := by
      have : ((Finset.univ.filter fun p : Fin M × Fin M ↦ ¬ G.Adj p.1 p.2).card : ℝ) ≤
          ((M + 2 * ∑ i : Fin M, (badIdx i).card : ℕ) : ℝ) := Nat.cast_le.mpr hnon_card
      push_cast at this
      exact this
    linarith
  have hsum_bad : ∑ i : Fin M, ((badIdx i).card : ℝ) ≤ (M : ℝ) * (8 * q ^ 3 / ε) := by
    calc
      ∑ i : Fin M, ((badIdx i).card : ℝ)
        ≤ ∑ _i : Fin M, (8 * q ^ 3 / ε) := Finset.sum_le_sum fun i _ ↦ hbad_bound i
      _ = (M : ℝ) * (8 * q ^ 3 / ε) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2E : (2 : ℝ) * (G.edgeFinset.card : ℝ) = ∑ i : Fin M, (G.degree i : ℝ) := by
    have h := SimpleGraph.sum_degrees_eq_twice_card_edges G
    exact_mod_cast h.symm
  have hM_big : (10 ^ 5 : ℝ) * 16 ≤ (M : ℝ) := by
    have hq4 : (16 : ℝ) ≤ q ^ 4 := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ q ^ 4 := pow_le_pow_left₀ (by norm_num) hq2 4
    nlinarith
  have h16_bound : 2 * ((M : ℝ) * (8 * q ^ 3 / ε)) ≤ (0.01 : ℝ) * (M : ℝ) ^ 2 := by
    have hq3 : 16 * q ^ 3 / ε ≤ (0.01 : ℝ) * (M : ℝ) := by
      have h1 : 16 * q ^ 3 ≤ (0.01 : ℝ) * (10 ^ 5 * q ^ 4) := by
        have hq3_pos : 0 ≤ q ^ 3 := pow_nonneg hqpos.le 3
        nlinarith [show q ^ 4 = q ^ 3 * q by ring]
      rw [div_le_iff₀ hε_pos]
      nlinarith
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hprod : 2 * ((M : ℝ) * (8 * q ^ 3 / ε)) = (M : ℝ) * (16 * q ^ 3 / ε) := by ring
    rw [hprod]
    nlinarith [sq (M : ℝ)]
  have hM_le : (M : ℝ) ≤ (0.01 : ℝ) * (M : ℝ) ^ 2 := by nlinarith [sq (M : ℝ)]
  have h2E_ge : (0.8 : ℝ) * (M : ℝ) ^ 2 ≤ (2 : ℝ) * (G.edgeFinset.card : ℝ) := by linarith
  linarith

/-- **Lemma 3.6** (`lm: bound beta`, `main.tex:714-747`):
The consistency graph on `M ≥ 10^5 q^4 / ε` distinct hyperplanes (with `ε < δ_0 / 6`) has
non-transitivity `nonTransitivity (consistencyGraph W g) ≤ 1 / 100`. -/
theorem consistencyGraph_nonTransitivity_le {n M : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (hn : 2 ≤ n)
    (W : Fin M → LinearSubspaceK F n (n - 1)) (hWinj : Function.Injective W)
    (g : Fin M → (Fin (n - 1) → F) → F)
    (hg_mem : ∀ i, g i ∈ restrictedFamily C (n - 1))
    {δ₀ ε : ℝ} (hδ₀ : δ₀ ≤ codeMinDist (restrictedFamily C (n - 2)))
    (hε_pos : 0 < ε) (hε_lt : ε < δ₀ / 6)
    (hM : 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 / ε ≤ (M : ℝ)) :
    nonTransitivity (consistencyGraph W g) ≤ 1 / 100 := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := Nat.cast_le.mpr (card_field_ge_two F)
  have hqpos : 0 < q := by linarith
  have hδ₀_pos : 0 < δ₀ := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  let G := consistencyGraph W g
  -- Show every non-edge `(i, j)` has at most `(1/100) * M` common neighbors.
  have hpair_bound : ∀ i j : Fin M, i ≠ j → ¬ G.Adj i j →
      ((Finset.univ.filter fun k : Fin M ↦ G.Adj i k ∧ G.Adj j k).card : ℝ) ≤
        (1 / 100 : ℝ) * (M : ℝ) := by
    intro i j hij hnadj
    have hneW : W i ≠ W j := fun h ↦ hij (hWinj h)
    let U : LinearSubspaceK F n (n - 2) :=
      ⟨(W i).1 ⊓ (W j).1, finrank_inf_hyperplanes' (W i) (W j) hneW⟩
    let common : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ G.Adj i k ∧ G.Adj j k
    -- No `k ∈ common` can satisfy `U.1 ≤ (W k).1` (otherwise `g i` and `g j` agree on `U`!).
    have hnot_le : ∀ k ∈ common, ¬ U.1 ≤ (W k).1 := by
      intro k hk hle
      have hG := (Finset.mem_filter.mp hk).2
      apply hnadj
      refine ⟨hij, fun x hxi hxj ↦ ?_⟩
      have hxk : x ∈ (W k).1 := hle ⟨hxi, hxj⟩
      exact (hG.1.2 x hxi hxk).trans (hG.2.2 x hxj hxk).symm
    by_cases hcom_ne : common.Nonempty
    · obtain ⟨k₀, hk₀⟩ := hcom_ne
      have hn3 : 3 ≤ n := (finrank_inf_codim_two_hyperplane hn U (W k₀) (hnot_le k₀ hk₀)).1
      -- Pull `U ∩ W_k` back to a hyperplane inside `U ≃ F^{n-2}` for each `k ∈ common`.
      let toHyp : {k : Fin M // k ∈ common} → LinearSubspaceK F (n - 2) ((n - 2) - 1) :=
        fun ⟨k, hk⟩ ↦
          pullSubspace U (U.1 ⊓ (W k).1) inf_le_left
            (by
              rw [(finrank_inf_codim_two_hyperplane hn U (W k) (hnot_le k hk)).2]; omega)
      let W' : Finset (LinearSubspaceK F (n - 2) ((n - 2) - 1)) := common.attach.image toHyp
      have hW'ne : W'.Nonempty := ⟨toHyp ⟨k₀, hk₀⟩, Finset.mem_image.mpr
        ⟨⟨k₀, hk₀⟩, Finset.mem_attach _ _, rfl⟩⟩
      let fi' := restrictLinear (evalOnSubspace (W i) (g i)) U
      let fj' := restrictLinear (evalOnSubspace (W j) (g j)) U
      have hfi'_mem : fi' ∈ restrictedFamily C (n - 2) :=
        restrictLinear_evalOnSubspace_mem hC inf_le_left (hg_mem i)
      have hfj'_mem : fj' ∈ restrictedFamily C (n - 2) :=
        restrictLinear_evalOnSubspace_mem hC inf_le_right (hg_mem j)
      have hne_fn : fi' ≠ fj' := by
        intro heq
        apply hnadj
        refine ⟨hij, fun x hxi hxj ↦ ?_⟩
        let y : Fin (n - 2) → F := (linearParam U).symm ⟨x, ⟨hxi, hxj⟩⟩
        have hy : linearEmbed U y = x := by simp [y, linearEmbed_apply]
        have hval := congrFun heq y
        simpa [fi', fj', restrictLinear_apply, hy] using hval
      let S : Finset (Fin (n - 2) → F) := Finset.univ.filter fun y ↦ fi' y ≠ fj' y
      have hμS_ge : δ₀ ≤ uniformMeasure S := by
        have h1 : uniformMeasure S = relHammingDist fi' fj' := by
          rw [uniformMeasure_eq, relHammingDist_eq_div]; congr 2
        rw [h1]
        exact hδ₀.trans (codeMinDist_le hfi'_mem hfj'_mem hne_fn)
      have hνS_zero : samplingMeasure W' S = 0 := by
        rw [samplingMeasure_eq_avg]
        have hnum : ∑ H ∈ W', ((S.filter fun y ↦ y ∈ H.1).card : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun H hH ↦ ?_
          obtain ⟨⟨k, hk⟩, -, rfl⟩ := Finset.mem_image.mp hH
          have hG := (Finset.mem_filter.mp hk).2
          have hemp : S.filter (fun y ↦ y ∈ (toHyp ⟨k, hk⟩).1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro y hy hyH
            have hne_y := (Finset.mem_filter.mp hy).2
            have hy_mem : linearEmbed U y ∈ U.1 ⊓ (W k).1 :=
              (mem_pullSubspace_iff U (U.1 ⊓ (W k).1) inf_le_left _ y).mp hyH
            apply hne_y
            simp only [fi', fj', restrictLinear_apply]
            exact (hG.1.2 (linearEmbed U y) hy_mem.1.1 hy_mem.2).trans
              (hG.2.2 (linearEmbed U y) hy_mem.1.2 hy_mem.2).symm
          rw [hemp, Finset.card_empty, Nat.cast_zero]
        rw [hnum, zero_div]
      -- Lemma 3.2 lower bound inside `U ≃ F^{n-2}` gives `|W'| ≤ 4 q / δ₀`
      have hW'_le : (W'.card : ℝ) ≤ 4 * q / δ₀ := by
        have hsamp := (hyperplane_sampling_lemma (by omega : 1 ≤ n - 2) W' hW'ne S).1
        rw [hνS_zero] at hsamp
        have hM'pos : (0 : ℝ) < (W'.card : ℝ) := Nat.cast_pos.mpr hW'ne.card_pos
        have h1 : δ₀ ≤ 4 * q / (W'.card : ℝ) := by linarith
        exact (le_div_iff₀ hδ₀_pos).mpr (by have := (le_div_iff₀ hM'pos).mp h1; linarith)
      -- Each fiber of `toHyp` has size `≤ q^3` (by `card_hyperplanes_containing_codim_three`)
      have hfib_le : ∀ H ∈ W',
          ((common.attach.filter fun p ↦ toHyp p = H).card : ℝ) ≤ q ^ 3 := by
        intro H _
        let V : LinearSubspaceK F n (n - 3) :=
          ⟨(pushSubspace U H).1, by rw [(pushSubspace U H).2]; omega⟩
        let _ : Fintype (LinearSubspaceK F n (n - 1)) := fintypeLinearSubspaceK F n (n - 1)
        have hcard_le : (common.attach.filter fun p ↦ toHyp p = H).card ≤
            (Finset.univ.filter fun K : LinearSubspaceK F n (n - 1) ↦ V.1 ≤ K.1).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ W p.1) (fun p hp ↦ ?_)
            (fun p₁ _ p₂ _ h ↦ Subtype.ext (hWinj h))
          have hEq : toHyp p = H := (Finset.mem_filter.mp hp).2
          have hpush : V.1 = U.1 ⊓ (W p.1).1 := by
            change (pushSubspace U H).1 = U.1 ⊓ (W p.1).1
            rw [← hEq]
            exact pushSubspace_pullSubspace U (U.1 ⊓ (W p.1).1) inf_le_left _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hpush]
          exact inf_le_right
        have hcod3 := card_hyperplanes_containing_codim_three (F := F) hn3 V
        exact (Nat.cast_le.mpr hcard_le).trans (by convert hcod3)
      have hcom_sum : (common.card : ℝ) =
          ∑ H ∈ W', ((common.attach.filter fun p ↦ toHyp p = H).card : ℝ) := by
        have hnat : common.card = ∑ H ∈ W', (common.attach.filter fun p ↦ toHyp p = H).card := by
          rw [← Finset.card_attach (s := common)]
          exact Finset.card_eq_sum_card_image toHyp common.attach
        exact_mod_cast hnat
      have hcom_le : (common.card : ℝ) ≤ 4 * q ^ 4 / δ₀ := by
        calc
          (common.card : ℝ)
            = ∑ H ∈ W', ((common.attach.filter fun p ↦ toHyp p = H).card : ℝ) := hcom_sum
          _ ≤ ∑ _H ∈ W', q ^ 3 := Finset.sum_le_sum hfib_le
          _ = (W'.card : ℝ) * q ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 * q / δ₀) * q ^ 3 := mul_le_mul_of_nonneg_right hW'_le (pow_nonneg hqpos.le 3)
          _ = 4 * q ^ 4 / δ₀ := by ring
      -- `4 q^4 / δ₀ ≤ 4 q^4 / (6 ε) < (1/100) * (10^5 q^4 / ε) ≤ (1/100) * M`
      have h4_le : 4 * q ^ 4 / δ₀ ≤ (1 / 100 : ℝ) * (M : ℝ) := by
        have h1 : 4 * q ^ 4 / δ₀ ≤ 4 * q ^ 4 / (6 * ε) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        have h2 : 4 * q ^ 4 / (6 * ε) ≤ (1 / 100 : ℝ) * (10 ^ 5 * q ^ 4 / ε) := by
          have hq4_nn : 0 ≤ q ^ 4 / ε := by positivity
          have : 4 * q ^ 4 / (6 * ε) = (4 / 6 : ℝ) * (q ^ 4 / ε) := by ring
          have : (1 / 100 : ℝ) * (10 ^ 5 * q ^ 4 / ε) = 1000 * (q ^ 4 / ε) := by ring
          linarith
        linarith
      exact hcom_le.trans h4_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hcom_ne
      change (common.card : ℝ) ≤ (1 / 100 : ℝ) * (M : ℝ)
      rw [hcom_ne, Finset.card_empty, Nat.cast_zero]
      positivity
  exact nonTransitivity_le_of_forall G (by norm_num) (fun i j hij hnadj ↦ by
    rw [Fintype.card_fin]
    exact hpair_bound i j hij hnadj)

end ConsistencyGraphBounds

section HyperplaneAgreementMain

variable {F : Type*} [Field F] [Fintype F]

/-- Second-moment lower bound on the probability that a random `t`-subspace `L` is covered by at
least one hyperplane in a nonempty collection `H_set` (`main.tex:793-828`):
`Pr_L [∀ H ∈ H_set, ¬ L ≤ H] < 2 q^t / |H_set|`. -/
private theorem prob_uncovered_subspace_lt {n t : ℕ} (htn : t + 2 ≤ n)
    (H_set : Finset (LinearSubspaceK F n (n - 1))) (hHne : H_set.Nonempty) :
    let _ : Fintype (LinearSubspaceK F n t) := fintypeLinearSubspaceK F n t
    let _ : DecidablePred (fun L : LinearSubspaceK F n t ↦ ∀ H ∈ H_set, ¬ L.1 ≤ H.1) :=
      Classical.decPred _
    ((Finset.univ.filter fun L : LinearSubspaceK F n t ↦ ∀ H ∈ H_set, ¬ L.1 ≤ H.1).card : ℝ) /
      (Fintype.card (LinearSubspaceK F n t) : ℝ) <
      2 * (Fintype.card F : ℝ) ^ t / (H_set.card : ℝ) := by
  classical
  intro _ _
  set q : ℝ := (Fintype.card F : ℝ)
  set M₁ : ℝ := (H_set.card : ℝ)
  have hq : 2 ≤ Fintype.card F := card_field_ge_two F
  have hqpos : 0 < q := Nat.cast_pos.mpr (by omega)
  have hM₁_pos : 0 < M₁ := Nat.cast_pos.mpr hHne.card_pos
  have hGn_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n t) : ℝ) := by
    rw [card_linearSubspaceK]; exact qBinom_pos hq (by omega)
  let N (L : LinearSubspaceK F n t) : ℕ := (H_set.filter fun H ↦ L.1 ≤ H.1).card
  set p₁ : ℝ := qBinom (Fintype.card F) (n - 1) t / qBinom (Fintype.card F) n t
  set p₂ : ℝ := qBinom (Fintype.card F) (n - 2) t / qBinom (Fintype.card F) n t
  have hp₁_ge : 1 / (2 * q ^ t) ≤ p₁ := qBinom_pred_div_qBinom_ge hq (by omega)
  have hp₁_pos : 0 < p₁ := lt_of_lt_of_le (by positivity) hp₁_ge
  have hp₂_le : p₂ ≤ p₁ ^ 2 := qBinom_sub_two_div_le_sq hq (by omega) (by omega)
  -- First moment: `∑ L, N L = M₁ * qBinom q (n - 1) t`
  have hsum1 : ∑ L : LinearSubspaceK F n t, (N L : ℝ) =
      M₁ * qBinom (Fintype.card F) (n - 1) t := by
    have hind : ∀ L : LinearSubspaceK F n t,
        (N L : ℝ) = ∑ H ∈ H_set, if L.1 ≤ H.1 then (1 : ℝ) else 0 := fun L ↦ by
      simp only [N, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero]
    simp_rw [hind]
    rw [Finset.sum_comm]
    have hH : ∀ H ∈ H_set,
        (∑ L : LinearSubspaceK F n t, if L.1 ≤ H.1 then (1 : ℝ) else 0) =
          qBinom (Fintype.card F) (n - 1) t := fun H _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcnt := card_linearSubspaceK_contained_in (k := t) H
      have heq : (Finset.univ.filter fun L : LinearSubspaceK F n t ↦ L.1 ≤ H.1).card =
          @Fintype.card (LinearSubspaceK F (n - 1) t) (fintypeLinearSubspaceK F (n - 1) t) := by
        convert hcnt
      rw [heq, card_linearSubspaceK]
    rw [Finset.sum_congr rfl hH, Finset.sum_const, nsmul_eq_mul]
  -- Second moment: `∑ L, (N L)^2 ≤ (M₁ * p₁ + M₁^2 * p₁^2) * qBinom q n t`
  have hsum2 : ∑ L : LinearSubspaceK F n t, (N L : ℝ) ^ 2 ≤
      (M₁ * p₁ + M₁ ^ 2 * p₁ ^ 2) * qBinom (Fintype.card F) n t := by
    have hind : ∀ L : LinearSubspaceK F n t,
        (N L : ℝ) ^ 2 =
          ∑ H₁ ∈ H_set, ∑ H₂ ∈ H_set, if L.1 ≤ H₁.1 ∧ L.1 ≤ H₂.1 then (1 : ℝ) else 0 := fun L ↦ by
      have h1 : (N L : ℝ) = ∑ H ∈ H_set, if L.1 ≤ H.1 then (1 : ℝ) else 0 := by
        simp only [N, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Nat.cast_ite,
          Nat.cast_one, Nat.cast_zero]
      rw [h1, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun H₂ _ ↦ by split_ifs <;> simp_all
    simp_rw [hind]
    rw [Finset.sum_comm]
    have hswap :
        ∑ H₁ ∈ H_set, ∑ L : LinearSubspaceK F n t, ∑ H₂ ∈ H_set,
            (if L.1 ≤ H₁.1 ∧ L.1 ≤ H₂.1 then (1 : ℝ) else 0) =
        ∑ H₁ ∈ H_set, ∑ H₂ ∈ H_set,
          ((Finset.univ.filter fun L : LinearSubspaceK F n t ↦
              L.1 ≤ (H₁.1 ⊓ H₂.1 : Submodule F (Fin n → F))).card : ℝ) := by
      refine Finset.sum_congr rfl fun H₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun H₂ _ ↦ ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      refine Finset.sum_congr rfl fun L _ ↦ by split_ifs <;> simp_all [le_inf_iff]
    rw [hswap]
    have hterm : ∀ H₁ ∈ H_set, ∀ H₂ ∈ H_set,
        ((Finset.univ.filter fun L : LinearSubspaceK F n t ↦
            L.1 ≤ (H₁.1 ⊓ H₂.1 : Submodule F (Fin n → F))).card : ℝ) ≤
          (if H₁ = H₂ then qBinom (Fintype.card F) (n - 1) t
            else qBinom (Fintype.card F) (n - 2) t) := by
      intro H₁ _ H₂ _
      split_ifs with heq
      · subst heq
        rw [inf_idem]
        have hcnt := card_linearSubspaceK_contained_in (k := t) H₁
        have h1 : (Finset.univ.filter fun L : LinearSubspaceK F n t ↦ L.1 ≤ H₁.1).card =
            @Fintype.card (LinearSubspaceK F (n - 1) t) (fintypeLinearSubspaceK F (n - 1) t) := by
          convert hcnt
        rw [h1, card_linearSubspaceK]
      · let U : LinearSubspaceK F n (n - 2) :=
          ⟨H₁.1 ⊓ H₂.1, finrank_inf_hyperplanes' H₁ H₂ heq⟩
        have hcnt := card_linearSubspaceK_contained_in (k := t) U
        have h1 : (Finset.univ.filter fun L : LinearSubspaceK F n t ↦ L.1 ≤ U.1).card =
            @Fintype.card (LinearSubspaceK F (n - 2) t) (fintypeLinearSubspaceK F (n - 2) t) := by
          convert hcnt
        change ((Finset.univ.filter fun L : LinearSubspaceK F n t ↦ L.1 ≤ U.1).card : ℝ) ≤ _
        rw [h1, card_linearSubspaceK]
    have hGn_ne : qBinom (Fintype.card F) n t ≠ 0 := ne_of_gt (qBinom_pos hq (by omega))
    have hp1_mul : p₁ * qBinom (Fintype.card F) n t = qBinom (Fintype.card F) (n - 1) t :=
      div_mul_cancel₀ _ hGn_ne
    have hp2_mul : p₂ * qBinom (Fintype.card F) n t = qBinom (Fintype.card F) (n - 2) t :=
      div_mul_cancel₀ _ hGn_ne
    have hqnm2_nn : 0 ≤ qBinom (Fintype.card F) (n - 2) t := (qBinom_pos hq (by omega)).le
    have hle1 : ∑ H₁ ∈ H_set, ∑ H₂ ∈ H_set,
          ((Finset.univ.filter fun L : LinearSubspaceK F n t ↦
              L.1 ≤ (H₁.1 ⊓ H₂.1 : Submodule F (Fin n → F))).card : ℝ) ≤
        M₁ * qBinom (Fintype.card F) (n - 1) t + M₁ ^ 2 * qBinom (Fintype.card F) (n - 2) t := by
      calc
        _ ≤ ∑ H₁ ∈ H_set, ∑ H₂ ∈ H_set,
              (if H₁ = H₂ then qBinom (Fintype.card F) (n - 1) t
                else qBinom (Fintype.card F) (n - 2) t) :=
            Finset.sum_le_sum fun H₁ h₁ ↦ Finset.sum_le_sum fun H₂ h₂ ↦ hterm H₁ h₁ H₂ h₂
        _ ≤ ∑ H₁ ∈ H_set,
              (qBinom (Fintype.card F) (n - 1) t + M₁ * qBinom (Fintype.card F) (n - 2) t) := by
            refine Finset.sum_le_sum fun H₁ h₁ ↦ ?_
            have hle_in : ∑ H₂ ∈ H_set,
                (if H₁ = H₂ then qBinom (Fintype.card F) (n - 1) t
                  else qBinom (Fintype.card F) (n - 2) t) ≤
                ∑ H₂ ∈ H_set, ((if H₁ = H₂ then qBinom (Fintype.card F) (n - 1) t else 0) +
                  qBinom (Fintype.card F) (n - 2) t) :=
              Finset.sum_le_sum fun H₂ _ ↦ by split_ifs <;> linarith
            refine hle_in.trans ?_
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq H_set H₁, Finset.sum_const, nsmul_eq_mul]
            simp only [h₁, ↓reduceIte]
            exact le_rfl
        _ = M₁ * qBinom (Fintype.card F) (n - 1) t +
              M₁ ^ 2 * qBinom (Fintype.card F) (n - 2) t := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc
      _ ≤ M₁ * qBinom (Fintype.card F) (n - 1) t +
            M₁ ^ 2 * qBinom (Fintype.card F) (n - 2) t := hle1
      _ = (M₁ * p₁ + M₁ ^ 2 * p₂) * qBinom (Fintype.card F) n t := by
          rw [← hp1_mul, ← hp2_mul]; ring
      _ ≤ (M₁ * p₁ + M₁ ^ 2 * p₁ ^ 2) * qBinom (Fintype.card F) n t := by
          have hqGn_nn : 0 ≤ qBinom (Fintype.card F) n t := (qBinom_pos hq (by omega)).le
          exact mul_le_mul_of_nonneg_right
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp₂_le (sq_nonneg M₁))) hqGn_nn
  -- Cauchy–Schwarz on `covered = {L | N L ≠ 0}`: `(∑ L, N L)^2 ≤ #covered * (∑ L, (N L)^2)`
  let covered : Finset (LinearSubspaceK F n t) := Finset.univ.filter fun L ↦ 0 < N L
  let uncov : Finset (LinearSubspaceK F n t) := Finset.univ.filter fun L ↦ ∀ H ∈ H_set, ¬ L.1 ≤ H.1
  have hcs : (∑ L : LinearSubspaceK F n t, (N L : ℝ)) ^ 2 ≤
      (covered.card : ℝ) * ∑ L : LinearSubspaceK F n t, (N L : ℝ) ^ 2 := by
    have hsum_cov : ∑ L : LinearSubspaceK F n t, (N L : ℝ) = ∑ L ∈ covered, (N L : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ covered) fun L _ hL ↦ ?_
      simp only [covered, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
        Nat.le_zero] at hL
      rw [hL, Nat.cast_zero]
    have hcs_cov : (∑ L ∈ covered, (N L : ℝ)) ^ 2 ≤
        (covered.card : ℝ) * ∑ L ∈ covered, (N L : ℝ) ^ 2 := by
      have h0 : 0 ≤ ∑ a ∈ covered, ∑ b ∈ covered, ((N a : ℝ) - (N b : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ a ∈ covered, ∑ b ∈ covered, ((N a : ℝ) - (N b : ℝ)) ^ 2 =
          2 * (covered.card : ℝ) * (∑ a ∈ covered, (N a : ℝ) ^ 2) -
            2 * (∑ a ∈ covered, (N a : ℝ)) ^ 2 := by
        have hterm : ∀ a b : LinearSubspaceK F n t,
            ((N a : ℝ) - (N b : ℝ)) ^ 2 =
              (N a : ℝ) ^ 2 - 2 * ((N a : ℝ) * (N b : ℝ)) + (N b : ℝ) ^ 2 := fun _ _ ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    rw [← hsum_cov] at hcs_cov
    refine hcs_cov.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact Finset.sum_le_univ_sum_of_nonneg fun L ↦ sq_nonneg _
  have hsum2_pos : 0 < ∑ L : LinearSubspaceK F n t, (N L : ℝ) ^ 2 := by
    have hsum1_pos : 0 < ∑ L : LinearSubspaceK F n t, (N L : ℝ) := by
      rw [hsum1]; exact mul_pos hM₁_pos (qBinom_pos hq (by omega))
    by_contra hle0
    push Not at hle0
    have hzero : ∑ L : LinearSubspaceK F n t, (N L : ℝ) ^ 2 = 0 :=
      le_antisymm hle0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hzero, mul_zero] at hcs
    nlinarith
  have hcov_uncov : (covered.card : ℝ) + (uncov.card : ℝ) =
      (Fintype.card (LinearSubspaceK F n t) : ℝ) := by
    have hcompl : uncov = Finset.univ.filter fun L ↦ ¬ (0 < N L) := by
      ext L
      simp only [uncov, N, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rw [hcompl]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (LinearSubspaceK F n t))) (p := fun L ↦ 0 < N L)
    rw [Finset.card_univ] at h
    exact_mod_cast h
  have hGn_eq : (Fintype.card (LinearSubspaceK F n t) : ℝ) = qBinom (Fintype.card F) n t :=
    card_linearSubspaceK (F := F) n t
  have hGn_ne : qBinom (Fintype.card F) n t ≠ 0 := ne_of_gt (qBinom_pos hq (by omega))
  have hp1_mul : p₁ * qBinom (Fintype.card F) n t = qBinom (Fintype.card F) (n - 1) t :=
    div_mul_cancel₀ _ hGn_ne
  -- From `hcs` and `hsum2`: `covered.card / Gn ≥ (M₁ * p₁) / (1 + M₁ * p₁)`
  have hcov_ge : (M₁ * p₁) / (1 + M₁ * p₁) ≤
      (covered.card : ℝ) / (Fintype.card (LinearSubspaceK F n t) : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hGn_pos]
    have h1 : (M₁ * p₁ * qBinom (Fintype.card F) n t) ^ 2 ≤
        (covered.card : ℝ) * ((M₁ * p₁ + M₁ ^ 2 * p₁ ^ 2) * qBinom (Fintype.card F) n t) := by
      calc
        (M₁ * p₁ * qBinom (Fintype.card F) n t) ^ 2
          = (∑ L : LinearSubspaceK F n t, (N L : ℝ)) ^ 2 := by
              rw [hsum1, ← hp1_mul]; ring
        _ ≤ (covered.card : ℝ) * ∑ L : LinearSubspaceK F n t, (N L : ℝ) ^ 2 := hcs
        _ ≤ (covered.card : ℝ) * ((M₁ * p₁ + M₁ ^ 2 * p₁ ^ 2) * qBinom (Fintype.card F) n t) :=
            mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg _)
    have hfac_pos : 0 < M₁ * p₁ * qBinom (Fintype.card F) n t :=
      mul_pos (mul_pos hM₁_pos hp₁_pos) (qBinom_pos hq (by omega))
    have hrew1 : (M₁ * p₁ * qBinom (Fintype.card F) n t) ^ 2 =
        (M₁ * p₁ * qBinom (Fintype.card F) n t) * (M₁ * p₁ * qBinom (Fintype.card F) n t) :=
      sq _
    have hrew2 : (covered.card : ℝ) * ((M₁ * p₁ + M₁ ^ 2 * p₁ ^ 2) * qBinom (Fintype.card F) n t) =
        ((covered.card : ℝ) * (1 + M₁ * p₁)) * (M₁ * p₁ * qBinom (Fintype.card F) n t) := by ring
    rw [hrew1, hrew2] at h1
    have h2 := le_of_mul_le_mul_right h1 hfac_pos
    rw [hGn_eq]
    exact h2
  have huncov_le : (uncov.card : ℝ) / (Fintype.card (LinearSubspaceK F n t) : ℝ) ≤
      1 / (1 + M₁ * p₁) := by
    have hcompl_div : (covered.card : ℝ) / (Fintype.card (LinearSubspaceK F n t) : ℝ) +
        (uncov.card : ℝ) / (Fintype.card (LinearSubspaceK F n t) : ℝ) = 1 := by
      rw [← add_div, hcov_uncov, div_self (ne_of_gt hGn_pos)]
    have hsub : 1 - (M₁ * p₁) / (1 + M₁ * p₁) = 1 / (1 + M₁ * p₁) := by
      have hne : 1 + M₁ * p₁ ≠ 0 := by positivity
      field_simp
      ring
    linarith
  have hstrict : 1 / (1 + M₁ * p₁) < 2 * q ^ t / M₁ := by
    have h1 : 1 / (1 + M₁ * p₁) < 1 / (M₁ * p₁) :=
      one_div_lt_one_div_of_lt (mul_pos hM₁_pos hp₁_pos) (by linarith)
    have h2 : 1 / (M₁ * p₁) ≤ 2 * q ^ t / M₁ := by
      rw [div_le_div_iff₀ (mul_pos hM₁_pos hp₁_pos) hM₁_pos]
      have hp1' : 1 ≤ 2 * q ^ t * p₁ := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * q ^ t)).mp hp₁_ge
        linarith
      nlinarith
    exact lt_of_lt_of_le h1 h2
  have hgoal := lt_of_le_of_lt huncov_le hstrict
  convert hgoal using 2

/-- **Lemma 3.1 (Hyperplane Agreement Lemma)** (`lm: hyperplane general`,
`main.tex:514-518, 749-832`):
Let `C` be an affine-invariant family of functions over `F^n` that is locally testable via the
`t`-space test with soundness function `c`, with `t + 2 ≤ n`, and let `δ₀` lower-bound the minimum
distance of `C_k` for `t ≤ k ≤ n`. If `0 < ε < δ₀ / 6`, `W` is a collection of `M = W.card` distinct
hyperplanes satisfying `M ≥ 10^5 q^4 / ε` and `20 q^t / M ≤ c(ε)`, and `f|_H` is `ε`-close to
`C_{n-1}` for every `H ∈ W`, then `f` is `4ε`-close to `C`. -/
theorem hyperplane_agreement_lemma {n t : ℕ} {C : Set ((Fin n → F) → F)}
    (hC : IsAffineInvariant C) (htn : t + 2 ≤ n)
    {c : ℝ → ℝ} (hLT : IsLocallyTestableViaSubspaceTest C t c)
    {δ₀ ε : ℝ} (hδ₀ : ∀ k, t ≤ k → k ≤ n → δ₀ ≤ codeMinDist (restrictedFamily C k))
    (hε_pos : 0 < ε) (hε_lt : ε < δ₀ / 6)
    (W : Finset (LinearSubspaceK F n (n - 1)))
    (hM_eps : 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 / ε ≤ (W.card : ℝ))
    (hM_c : 20 * (Fintype.card F : ℝ) ^ t / (W.card : ℝ) ≤ c ε)
    (f : (Fin n → F) → F)
    (hclose : ∀ H ∈ W, IsClose (restrictLinear f H) (restrictedFamily C (n - 1)) ε) :
    IsClose f C (4 * ε) := by
  classical
  rw [isClose_iff]
  have hn2 : 2 ≤ n := by omega
  have hδ₀_pos : 0 < δ₀ := by linarith
  have hδ₀_n2 : δ₀ ≤ codeMinDist (restrictedFamily C (n - 2)) := hδ₀ (n - 2) (by omega) (by omega)
  have hδ₀_n1 : δ₀ ≤ codeMinDist (restrictedFamily C (n - 1)) := hδ₀ (n - 1) (by omega) (by omega)
  have hδ₀_n : δ₀ ≤ codeMinDist (restrictedFamily C n) := hδ₀ n (by omega) le_rfl
  have hCn1_ne : (restrictedFamily C (n - 1)).Nonempty :=
    (codeMinDist_pos_implies (lt_of_lt_of_le hδ₀_pos hδ₀_n1)).1.nonempty
  have hC_ne : C.Nonempty := by
    obtain ⟨g, hg⟩ := hCn1_ne
    obtain ⟨h, hh, -, -⟩ := mem_restrictedFamily_iff.mp hg
    exact ⟨h, hh⟩
  -- Enumerate `W` as `Wvec : Fin M → LinearSubspaceK F n (n - 1)`
  let M := W.card
  let eW : Fin M ≃ {H // H ∈ W} := W.equivFin.symm
  let Wvec : Fin M → LinearSubspaceK F n (n - 1) := fun i ↦ (eW i).1
  have hWinj : Function.Injective Wvec := fun i j h ↦ eW.injective (Subtype.ext h)
  -- Pick closest local codewords `g i ∈ C_{n-1}` for each `i : Fin M`
  have hex_g : ∀ i : Fin M, ∃ g ∈ restrictedFamily C (n - 1),
      relHammingDist g (restrictLinear f (Wvec i)) ≤ ε := fun i ↦ by
    obtain ⟨g, hg, hdist⟩ := exists_closest_in_family (restrictLinear f (Wvec i)) hCn1_ne
    refine ⟨g, hg, ?_⟩
    rw [relHammingDist_comm, hdist]
    exact (isClose_iff _ _ _).mp (hclose (Wvec i) (eW i).2)
  choose g hg_mem hg_close using hex_g
  -- Apply Lemmas 3.5, 3.6, and 3.4 to extract a clique `K ⊆ Fin M` of size `≥ 0.2 M`
  let G := consistencyGraph Wvec g
  have hG_edges : (0.4 : ℝ) * (M : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) :=
    consistencyGraph_many_edges hC hn2 Wvec hWinj f g hg_mem hδ₀_n2 hε_pos hε_lt hg_close hM_eps
  have hG_beta : nonTransitivity G ≤ 1 / 100 :=
    consistencyGraph_nonTransitivity_le hC hn2 Wvec hWinj g hg_mem hδ₀_n2 hε_pos hε_lt hM_eps
  obtain ⟨H, hHG, hHtr, hHrem⟩ := raz_safra_transitive_subgraph G
  have hHrem' := hHrem
  rw [Fintype.card_fin] at hHrem'
  have hsqrt_le : Real.sqrt (nonTransitivity G) ≤ 1 / 10 := by
    have h1 := Real.sqrt_le_sqrt hG_beta
    have h10 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hH_edges : (0.1 : ℝ) * (M : ℝ) ^ 2 ≤ (H.edgeFinset.card : ℝ) := by
    have hMsq : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  obtain ⟨K, hK_clique, hK_size⟩ := exists_large_clique_of_transitive H hHtr
  have hK_cliqueG : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G.Adj i j :=
    fun i hi j hj hij ↦ hHG (hK_clique i hi j hj hij)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_eps
  have hK_ge : (0.2 : ℝ) * (M : ℝ) ≤ (K.card : ℝ) := by
    have hcast : (2 : ℝ) * (H.edgeFinset.card : ℝ) ≤ (K.card : ℝ) * (M : ℝ) := by
      rw [Fintype.card_fin] at hK_size
      exact_mod_cast hK_size
    nlinarith
  have hKne : K.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hK_ge
    linarith
  -- Stitch the global function `F_glob : (Fin n → F) → F` from `{g i}_{i ∈ K}`
  let F_glob : (Fin n → F) → F := fun x ↦
    if h : ∃ i ∈ K, x ∈ (Wvec i).1 then evalOnSubspace (Wvec h.choose) (g h.choose) x else 0
  have hF_agree : ∀ i ∈ K, ∀ x ∈ (Wvec i).1, F_glob x = evalOnSubspace (Wvec i) (g i) x := by
    intro i hi x hxi
    have hex : ∃ j ∈ K, x ∈ (Wvec j).1 := ⟨i, hi, hxi⟩
    simp only [F_glob, hex, ↓reduceDIte]
    set j := hex.choose
    have hjK : j ∈ K := hex.choose_spec.1
    have hxj : x ∈ (Wvec j).1 := hex.choose_spec.2
    by_cases hji : j = i
    · subst hji; rfl
    · exact (hK_cliqueG j hjK i hi hji).2 x hxj hxi
  -- Part 1: `relHammingDist f F_glob ≤ 3 * ε` via Lemma 3.2 on `H_set = K.image Wvec`
  let H_set : Finset (LinearSubspaceK F n (n - 1)) := K.image Wvec
  have hH_card : H_set.card = K.card := Finset.card_image_of_injective K hWinj
  have hHne : H_set.Nonempty := hKne.image Wvec
  have hdist_fF : relHammingDist f F_glob ≤ 3 * ε := by
    let S : Finset (Fin n → F) := Finset.univ.filter fun x ↦ f x ≠ F_glob x
    have hμS : uniformMeasure S = relHammingDist f F_glob := by
      rw [uniformMeasure_eq, relHammingDist_eq_div]; congr 2
    have hνS : samplingMeasure H_set S ≤ ε := by
      rw [samplingMeasure_eq_avg]
      have hterm : ∀ H' ∈ H_set,
          ((S.filter fun x ↦ x ∈ H'.1).card : ℝ) ≤ ε * (Fintype.card F : ℝ) ^ (n - 1) := by
        intro H' hH'
        obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp hH'
        have hcard_eq : (S.filter fun x ↦ x ∈ (Wvec i).1).card =
            hammingDist (g i) (restrictLinear f (Wvec i)) := by
          simp only [hammingDist]
          refine Finset.card_bij
            (fun x hx ↦ (linearParam (Wvec i)).symm ⟨x, (Finset.mem_filter.mp hx).2⟩)
            (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) ?_
          · have hfx := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
            have hxW := (Finset.mem_filter.mp hx).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hlin : linearEmbed (Wvec i) ((linearParam (Wvec i)).symm ⟨x, hxW⟩) = x := by
              simp [linearEmbed_apply]
            rw [restrictLinear_apply, hlin]
            intro heq
            apply hfx
            rw [hF_agree i hiK x hxW]
            have h2 : evalOnSubspace (Wvec i) (g i) x =
                g i ((linearParam (Wvec i)).symm ⟨x, hxW⟩) := by
              unfold evalOnSubspace
              simp [hxW]
            rw [h2, heq]
          · have h1 := congrArg (linearEmbed (Wvec i)) h
            simpa [linearEmbed_apply] using h1
          · intro z hz
            have hne_z := (Finset.mem_filter.mp hz).2
            have hzW : linearEmbed (Wvec i) z ∈ (Wvec i).1 := by
              rw [linearEmbed_apply]; exact (linearParam (Wvec i) z).2
            refine ⟨linearEmbed (Wvec i) z,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hzW⟩, ?_⟩
            · rw [hF_agree i hiK _ hzW, evalOnSubspace_linearEmbed]
              simpa [restrictLinear_apply] using hne_z.symm
            · apply (linearParam (Wvec i)).injective
              rw [LinearEquiv.apply_symm_apply]
              apply Subtype.ext
              exact linearEmbed_apply (Wvec i) z
        rw [hcard_eq]
        have hcl := hg_close i
        rw [relHammingDist_eq_div] at hcl
        exact (div_le_iff₀ (card_field_pow_pos F (n - 1))).mp hcl
      have hden_pos : (0 : ℝ) < (H_set.card : ℝ) * (Fintype.card F : ℝ) ^ (n - 1) :=
        mul_pos (Nat.cast_pos.mpr hHne.card_pos) (card_field_pow_pos F (n - 1))
      rw [div_le_iff₀ hden_pos]
      calc
        ∑ H' ∈ H_set, ((S.filter fun x ↦ x ∈ H'.1).card : ℝ)
          ≤ ∑ _H' ∈ H_set, (ε * (Fintype.card F : ℝ) ^ (n - 1)) := Finset.sum_le_sum hterm
        _ = ε * ((H_set.card : ℝ) * (Fintype.card F : ℝ) ^ (n - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsamp := (hyperplane_sampling_lemma (by omega : 1 ≤ n) H_set hHne S).1
    rw [hμS] at hsamp
    have h4q_le : 4 * (Fintype.card F : ℝ) / (H_set.card : ℝ) ≤ ε := by
      have hH_ge : (0.2 : ℝ) * (M : ℝ) ≤ (H_set.card : ℝ) := by rw [hH_card]; exact hK_ge
      have hH_pos : (0 : ℝ) < (H_set.card : ℝ) := lt_of_lt_of_le (by positivity) hH_ge
      rw [div_le_iff₀ hH_pos]
      have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast card_field_ge_two F
      have hq_le : (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) ^ 4 := by
        have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        nlinarith [show (Fintype.card F : ℝ) ^ 4 = (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ 3
          by ring]
      have hM_eps' : 10 ^ 5 * (Fintype.card F : ℝ) ^ 4 ≤ (M : ℝ) * ε :=
        (div_le_iff₀ hε_pos).mp hM_eps
      nlinarith
    linarith
  -- Part 2: `distToFamily F_glob C ≤ ε` via `t`-space local testability & second moment
  have hdist_FC : distToFamily F_glob C ≤ ε := by
    let _ : Fintype (LinearSubspaceK F n t) := fintypeLinearSubspaceK F n t
    have hrej_le : subspaceRejectProb C t F_glob < c ε := by
      rw [subspaceRejectProb_eq]
      have hsub : (Finset.univ.filter fun L : LinearSubspaceK F n t ↦
            restrictLinear F_glob L ∉ restrictedFamily C t) ⊆
          (Finset.univ.filter fun L : LinearSubspaceK F n t ↦ ∀ H' ∈ H_set, ¬ L.1 ≤ H'.1) := by
        intro L hL
        have hnotmem := (Finset.mem_filter.mp hL).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun H' hH' hLH ↦ hnotmem ?_⟩
        obtain ⟨i, hiK, rfl⟩ := Finset.mem_image.mp hH'
        have hEq : restrictLinear F_glob L =
            restrictLinear (evalOnSubspace (Wvec i) (g i)) L := by
          ext z
          rw [restrictLinear_apply, restrictLinear_apply]
          exact hF_agree i hiK (linearEmbed L z)
            (hLH (by rw [linearEmbed_apply]; exact (linearParam L z).2))
        rw [hEq]
        exact restrictLinear_evalOnSubspace_mem hC hLH (hg_mem i)
      have hcard_le : ((Finset.univ.filter fun L : LinearSubspaceK F n t ↦
            restrictLinear F_glob L ∉ restrictedFamily C t).card : ℝ) ≤
          ((Finset.univ.filter fun L : LinearSubspaceK F n t ↦
            ∀ H' ∈ H_set, ¬ L.1 ≤ H'.1).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      have hGn_pos : (0 : ℝ) < (Fintype.card (LinearSubspaceK F n t) : ℝ) := by
        rw [card_linearSubspaceK]; exact qBinom_pos (card_field_ge_two F) (by omega)
      have hprob_lt := prob_uncovered_subspace_lt htn H_set hHne
      have h2_le : 2 * (Fintype.card F : ℝ) ^ t / (H_set.card : ℝ) ≤
          20 * (Fintype.card F : ℝ) ^ t / (M : ℝ) := by
        have hH_ge : (0.2 : ℝ) * (M : ℝ) ≤ (H_set.card : ℝ) := by rw [hH_card]; exact hK_ge
        have hH_pos : (0 : ℝ) < (H_set.card : ℝ) := lt_of_lt_of_le (by positivity) hH_ge
        rw [div_le_div_iff₀ hH_pos hM_pos]
        have hqt_nn : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ t := pow_nonneg (card_field_pos F).le t
        nlinarith
      have h1 : ((Finset.univ.filter fun L : LinearSubspaceK F n t ↦
            restrictLinear F_glob L ∉ restrictedFamily C t).card : ℝ) /
            (Fintype.card (LinearSubspaceK F n t) : ℝ) <
          2 * (Fintype.card F : ℝ) ^ t / (H_set.card : ℝ) :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right hcard_le hGn_pos.le) (by convert hprob_lt)
      refine lt_of_lt_of_le ?_ (h2_le.trans hM_c)
      convert h1 using 2
      congr 2
      ext; simp
    have hc_lt : c (distToFamily F_glob C) < c ε :=
      lt_of_le_of_lt (((isLocallyTestableViaSubspaceTest_iff C t c).mp hLT).2.2.2 F_glob) hrej_le
    by_contra hgt
    push Not at hgt
    have hc_le : c ε ≤ c (distToFamily F_glob C) :=
      ((isLocallyTestableViaSubspaceTest_iff C t c).mp hLT).2.1 hgt.le
    linarith
  -- Combine Parts 1 & 2 via triangle inequality
  calc
    distToFamily f C ≤ relHammingDist f F_glob + distToFamily F_glob C :=
      distToFamily_triangle f F_glob hC_ne
    _ ≤ 3 * ε + ε := add_le_add hdist_fF hdist_FC
    _ = 4 * ε := by ring

end HyperplaneAgreementMain

end Papers.arxiv_2605_22813
