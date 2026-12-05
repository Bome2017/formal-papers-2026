module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Quiver.Basic
public import Papers.arxiv_2608_21238.Lattice
public import Papers.arxiv_2608_21238.PrepotentialAndWeights
public import Papers.arxiv_2608_21238.Automorphisms
public import Papers.arxiv_2608_21238.VolumeAndMappingTorus

/-!
# 4d $\mathcal{N}=1$ Quivers, Witten Anomaly Cancellation, and the 5-Step Flux-Torus Recipe

Formalizes Sections 2.1–2.3, 5.5–5.6, Section 6, and Appendix C of Braun, Lewis, Sacchi, and
Schäfer-Nameki, *$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`) under
standard Lean axioms:

- 4d $\mathcal{N}=1$ quiver gauge theories (`QuiverGaugeTheory`) for the basic flux tube,
  $\Phi$-gluing, $S$-gluing, mixed gluing, $(n, q)$ wheel flux tori, and general domain-wall flux
  tori, proving conjugate-pair mass cancellation (`wallChiralCount_add_integrating_out`), the
  operator and 8-chiral identities on $\mu_{t,4}^\varepsilon w_\alpha^\varepsilon$, and vanishing
  Witten global $SU(2)$ anomaly at every gauged node.
- The Eichler monodromy homomorphism $\mathcal{M}[\mathcal{F} + \mathcal{F}'] =
  \mathcal{M}[\mathcal{F}] \mathcal{M}[\mathcal{F}']$ and the complete 5-step flux-torus existence
  and uniqueness recipe (`flux_torus_five_step_recipe`).

## Main declarations

- `Papers.arxiv_2608_21238.QuiverGaugeTheory`, `basicFluxTubeQuiver`, `phiGluedTubeQuiver`,
  `sGluedTubeQuiver`, `mixedGluedTubeQuiver`, `wheelFluxTorusQuiver`,
  `wheelFluxTorusQuiver_two_q_counterexample`, `generalFluxTorusQuiver`
- `Papers.arxiv_2608_21238.wallComp_muTN_four_weylReflection_eq`,
  `wallChiralCount_prefixBitVector_four_add`, `even_su2ChiralDoubletCount_wheelFluxTorus`,
  `even_su2ChiralDoubletCount_generalFluxTorus`
- `Papers.arxiv_2608_21238.rootBlockTriple`, `concatRootBlockBitVectors`, `alternatingWalls`,
  `stackWalls_alternatingWalls_concatRootBlockBitVectors`,
  `concatRootBlockBitVectors_four_alpha1`, `flux_torus_five_step_recipe`,
  `flux_torus_five_step_recipe_witness`

## Source correspondence

- `G2-SCFT.tex` Sections 2.1–2.3, Equations `\label{eq:basicflux}`,
  Figures 1–5
- `G2-SCFT.tex` Sections 5.5–5.6, Equations `\label{eq: Rplus building block}`, `\label{eq:
  homomorphism property}`
- `G2-SCFT.tex` Section 6 (`\label{sec: summary of construction}`, Steps 1–5) and Appendix C

## Formalization notes

- `G2-SCFT.tex` line 914 describes the general $(n, q)$ wheel flux-torus quiver as having
  "$2q$ gauge nodes $\mathfrak{su}(2)$", whereas `G2-SCFT.tex` line 910, Figures 1, 21, and 25
  ($q = 1$), and line 4503 ($(\mu_{t,3}^\varepsilon \mu_s^\varepsilon \mu_{t,4}^\varepsilon
  \mu_s^\varepsilon)^{2q}$ with $4q$ $\mu_s$ walls) require $4q$ copies of the basic flux tube
  and hence $4q$ gauge $SU(2)$ nodes (`wheelFluxTorusQuiver` on `Fin (4 * q) ⊕ Fin 2`): at
  $q = 1$, two copies of `basicFluxTubeQuiver` have flux $2\mathcal{F}_{\mathrm{basic}}$ with
  $0$-th coordinate $-1 \neq -2$ (`wheelFluxTorusQuiver_two_q_counterexample`).
-/

public section

namespace Papers.arxiv_2608_21238

open scoped BigOperators
open TauCeti

/-! ### 3. 4d $\mathcal{N}=1$ Quivers, Integrating Out Chirals, and Witten Anomaly -/

/-- A 4d $\mathcal{N}=1$ quiver gauge theory on vertex type `V`, extending `Quiver V` with node
ranks `nodeRank : V → ℕ`, gauge-node indicator `isGauge : V → Bool`, and 6d flux vector. -/
structure QuiverGaugeTheory (V : Type*) extends Quiver V where
  /-- Unitary rank $N_v$ of the gauge or flavor symmetry factor at vertex `v`. -/
  nodeRank : V → ℕ
  /-- Boolean indicator distinguishing dynamical gauge nodes (`true`) from flavor nodes. -/
  isGauge : V → Bool
  /-- Associated 8-component 6d E-string flavor flux vector in $\mathbb{Q}^8$. -/
  flux : Fin 8 → ℚ

/-- Total number of fundamental chiral doublets charged under a gauged $SU(2)$ node `g`. -/
def su2ChiralDoubletCount {V : Type*} (Q : QuiverGaugeTheory V) [Fintype V]
    [∀ u v : V, Fintype (Q.Hom u v)] (g : V) : ℕ :=
  ∑ w : V, (Fintype.card (Q.Hom g w) + Fintype.card (Q.Hom w g)) * Q.nodeRank w

theorem su2ChiralDoubletCount_apply {V : Type*} (Q : QuiverGaugeTheory V) [Fintype V]
    [∀ u v : V, Fintype (Q.Hom u v)] (g : V) :
    su2ChiralDoubletCount Q g =
      ∑ w : V, (Fintype.card (Q.Hom g w) + Fintype.card (Q.Hom w g)) * Q.nodeRank w := by rfl

/-- Nodes of the basic E-string flux tube quiver ($SU(2)_L \times SU(2)_R \times SU(8)$). -/
abbrev BasicTubeNode : Type := Fin 3

/-- The basic E-string flux tube quiver theory with flux $(-\frac{1}{2}^8)$. -/
@[expose]
def basicFluxTubeQuiver : QuiverGaugeTheory BasicTubeNode where
  Hom u v := Fin (if (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 1 else 0)
  nodeRank u := if u = 2 then 8 else 2
  isGauge _ := false
  flux := basicFluxTubeWeight

theorem basicFluxTubeQuiver_flux :
    basicFluxTubeQuiver.flux = basicFluxTubeWeight ∧
      basicFluxTubeQuiver.flux ∈ fieldTheoryE8Lattice :=
  ⟨rfl, basicFluxTubeWeight_mem_fieldTheoryE8Lattice⟩

/-- Nodes of a two-tube $\Phi$-glued or $S$-glued quiver. -/
abbrev GluedTubeNode : Type := Fin 4

/-- The $\Phi$-glued two-tube quiver theory with flux $(-1^8)$. -/
@[expose]
def phiGluedTubeQuiver : QuiverGaugeTheory GluedTubeNode where
  Hom u v :=
    Fin (if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨
        (u = 3 ∧ v = 1) ∨ (u = 2 ∧ v = 3) then 1 else 0)
  nodeRank u := if u = 3 then 8 else 2
  isGauge u := u == 1
  flux := basicFluxTubeWeight + basicFluxTubeWeight

instance instFintypePhiGluedHom (u v : GluedTubeNode) : Fintype (phiGluedTubeQuiver.Hom u v) :=
  Fin.fintype _

/-- The $S$-glued two-tube quiver theory with vanishing flux $0^8$. -/
@[expose]
def sGluedTubeQuiver : QuiverGaugeTheory GluedTubeNode where
  Hom u v :=
    Fin (if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 3) then 1 else 0)
  nodeRank u := if u = 3 then 8 else 2
  isGauge u := u == 1
  flux := basicFluxTubeWeight - basicFluxTubeWeight

instance instFintypeSGluedHom (u v : GluedTubeNode) : Fintype (sGluedTubeQuiver.Hom u v) :=
  Fin.fintype _

theorem phiGluedTubeQuiver_properties :
    phiGluedTubeQuiver.flux = (fun _ ↦ -1) ∧
      phiGluedTubeQuiver.flux ∈ fieldTheoryE8Lattice ∧
      su2ChiralDoubletCount phiGluedTubeQuiver 1 = 12 := by
  refine ⟨?_, fieldTheoryE8Lattice.add_mem basicFluxTubeWeight_mem_fieldTheoryE8Lattice
    basicFluxTubeWeight_mem_fieldTheoryE8Lattice, ?_⟩
  · ext i; change basicFluxTubeWeight i + basicFluxTubeWeight i = -1
    rw [basicFluxTubeWeight_apply]; norm_num
  · rw [su2ChiralDoubletCount_apply]; simp only [Fin.sum_univ_four]; decide

theorem sGluedTubeQuiver_properties :
    sGluedTubeQuiver.flux = 0 ∧ su2ChiralDoubletCount sGluedTubeQuiver 1 = 4 := by
  refine ⟨?_, by rw [su2ChiralDoubletCount_apply]; simp only [Fin.sum_univ_four]; decide⟩
  ext i; change basicFluxTubeWeight i - basicFluxTubeWeight i = 0; ring

/-- Flux vector $(-1^{2n}, 0^{8-2n})$ of the mixed gluing of two basic flux tubes. -/
def mixedGluingFlux (n : Fin 5) : Fin 8 → ℚ := fun i ↦ if i.val < 2 * n.val then -1 else 0

@[simp]
theorem mixedGluingFlux_apply (n : Fin 5) (i : Fin 8) :
    mixedGluingFlux n i = if i.val < 2 * n.val then -1 else 0 := by rfl

/-- Nodes of the mixed-glued two-tube quiver. -/
abbrev MixedTubeNode : Type := Fin 5

/-- Mixed-glued two-tube quiver theory realizing flux $(-1^{2n}, 0^{8-2n})$. -/
@[expose]
def mixedGluedTubeQuiver (n : Fin 5) : QuiverGaugeTheory MixedTubeNode where
  Hom u v :=
    Fin (if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 2) then 1 else 0)
  nodeRank u := if u = 3 then 2 * n.val else if u = 4 then 8 - 2 * n.val else 2
  isGauge u := u == 1
  flux := mixedGluingFlux n

instance instFintypeMixedGluedHom (n : Fin 5) (u v : MixedTubeNode) :
    Fintype ((mixedGluedTubeQuiver n).Hom u v) :=
  Fin.fintype _

theorem mixedGluedTubeQuiver_properties (n : Fin 5) :
    mixedGluingFlux n =
        (basicFluxTubeWeight + fun i : Fin 8 ↦
          if i.val < 2 * n.val then -(1 / 2 : ℚ) else (1 / 2 : ℚ)) ∧
      mixedGluingFlux n ∈ fieldTheoryE8Lattice ∧
      su2ChiralDoubletCount (mixedGluedTubeQuiver n) 1 = 4 + 2 * n.val := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; rw [mixedGluingFlux_apply, Pi.add_apply, basicFluxTubeWeight_apply]
    split_ifs <;> norm_num
  · rw [mem_fieldTheoryE8Lattice_iff, mem_so16WeightLattice_iff]
    refine ⟨Or.inl fun i ↦ ?_, -(n.val : ℤ), ?_⟩
    · rw [mixedGluingFlux_apply]; split_ifs
      · exact ⟨-1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
    · fin_cases n <;> (simp only [mixedGluingFlux_apply, Fin.sum_univ_eight]; norm_num)
  · fin_cases n <;>
      (rw [su2ChiralDoubletCount_apply]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; decide)

/-- The $(n, q)$ wheel flux-torus quiver theory on `Fin (4 * q) ⊕ Fin 2`, realizing flux
$((-2q)^{2n}, 0^{8-2n})$. -/
@[expose]
def wheelFluxTorusQuiver (n : Fin 5) (q : ℕ) : QuiverGaugeTheory (Fin (4 * q) ⊕ Fin 2) where
  Hom u v := Fin <|
    match u, v with
    | Sum.inl i, Sum.inl j => if (i.val + 1) % (4 * q) = j.val then 1 else 0
    | Sum.inl i, Sum.inr a =>
      if (a = 0 ∧ i.val % 2 = 0) ∨ (a = 1 ∧ i.val % 4 = 2) then 1 else 0
    | Sum.inr a, Sum.inl i =>
      if (a = 0 ∧ i.val % 2 = 1) ∨ (a = 1 ∧ i.val % 4 = 0) then 1 else 0
    | Sum.inr _, Sum.inr _ => 0
  nodeRank
    | Sum.inl _ => 2
    | Sum.inr a => if a = 0 then 2 * n.val else 8 - 2 * n.val
  isGauge
    | Sum.inl _ => true
    | Sum.inr _ => false
  flux := fun idx ↦ if idx.val < 2 * n.val then -(2 * (q : ℚ)) else 0

instance instFintypeWheelHom (n : Fin 5) (q : ℕ) (u v : Fin (4 * q) ⊕ Fin 2) :
    Fintype ((wheelFluxTorusQuiver n q).Hom u v) :=
  Fin.fintype _

private theorem card_fin_inst {m : ℕ} [inst : Fintype (Fin m)] :
    @Fintype.card (Fin m) inst = m :=
  Subsingleton.elim inst (Fin.fintype m) ▸ Fintype.card_fin m

private theorem card_wheelHom (n : Fin 5) (q : ℕ) (u v : Fin (4 * q) ⊕ Fin 2)
    [inst : Fintype ((wheelFluxTorusQuiver n q).Hom u v)] :
    @Fintype.card ((wheelFluxTorusQuiver n q).Hom u v) inst =
      match u, v with
      | Sum.inl i, Sum.inl j => if (i.val + 1) % (4 * q) = j.val then 1 else 0
      | Sum.inl i, Sum.inr a =>
        if (a = 0 ∧ i.val % 2 = 0) ∨ (a = 1 ∧ i.val % 4 = 2) then 1 else 0
      | Sum.inr a, Sum.inl i =>
        if (a = 0 ∧ i.val % 2 = 1) ∨ (a = 1 ∧ i.val % 4 = 0) then 1 else 0
      | Sum.inr _, Sum.inr _ => 0 :=
  @card_fin_inst _ inst

private theorem cycle_succ_pred_sum {M : ℕ} (hM : 1 ≤ M) (i : Fin M) :
    (∑ j : Fin M,
      ((if (i.val + 1) % M = j.val then 1 else 0) +
        (if (j.val + 1) % M = i.val then 1 else 0))) = 2 := by
  rw [Finset.sum_add_distrib]
  let s : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ (by omega)⟩
  let p : Fin M := ⟨(i.val + (M - 1)) % M, Nat.mod_lt _ (by omega)⟩
  have hs : (∑ j : Fin M, if (i.val + 1) % M = j.val then 1 else 0) = 1 := by
    have hiff : ∀ j : Fin M, ((i.val + 1) % M = j.val) ↔ j = s := fun j ↦
      ⟨fun h ↦ Fin.ext h.symm, fun h ↦ h ▸ rfl⟩
    simp [hiff]
  have hp : (∑ j : Fin M, if (j.val + 1) % M = i.val then 1 else 0) = 1 := by
    have hm1 : (M - 1) % M = M - 1 := Nat.mod_eq_of_lt (by omega)
    have hiff : ∀ j : Fin M, ((j.val + 1) % M = i.val) ↔ j = p := fun j ↦ by
      have hi_lt : i.val < M := i.isLt; have hj_lt : j.val < M := j.isLt
      constructor
      · intro h; ext; change j.val = (i.val + (M - 1)) % M
        by_cases hj1 : j.val + 1 = M
        · rw [hj1, Nat.mod_self] at h; rw [← h, zero_add, hm1]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h
          rw [show i.val + (M - 1) = j.val + M by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj_lt]
      · rintro rfl; change ((i.val + (M - 1)) % M + 1) % M = i.val
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, hm1, show M - 1 + 1 = M by omega, Nat.mod_self]
        · have hi1 : (i.val - 1) % M = i.val - 1 := Nat.mod_eq_of_lt (by omega)
          rw [show i.val + (M - 1) = (i.val - 1) + M by omega, Nat.add_mod_right, hi1,
            show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi_lt]
    simp [hiff]
  rw [hs, hp]

/-- Witten global $SU(2)$ anomaly cancellation on every $(n, q)$ wheel flux-torus quiver
($q \ge 1$). -/
theorem even_su2ChiralDoubletCount_wheelFluxTorus (n : Fin 5) {q : ℕ} (hq : 1 ≤ q)
    (i : Fin (4 * q)) :
    (wheelFluxTorusQuiver n q).flux ∈ fieldTheoryE8Lattice ∧
      su2ChiralDoubletCount (wheelFluxTorusQuiver n q) (Sum.inl i) =
        (if i.val % 2 = 0 then 12 else 4 + 2 * n.val) ∧
      Even (su2ChiralDoubletCount (wheelFluxTorusQuiver n q) (Sum.inl i)) := by
  have hflux_eq : (wheelFluxTorusQuiver n q).flux = (2 * (q : ℤ)) • mixedGluingFlux n := by
    ext idx
    change (if idx.val < 2 * n.val then -(2 * (q : ℚ)) else 0) =
      (2 * (q : ℤ)) • mixedGluingFlux n idx
    rw [mixedGluingFlux_apply, zsmul_eq_mul]; push_cast; split_ifs <;> ring
  have hmem : (wheelFluxTorusQuiver n q).flux ∈ fieldTheoryE8Lattice :=
    hflux_eq ▸ fieldTheoryE8Lattice.zsmul_mem
      (mixedGluedTubeQuiver_properties n).2.1 (2 * (q : ℤ))
  have hcnt : su2ChiralDoubletCount (wheelFluxTorusQuiver n q) (Sum.inl i) =
      if i.val % 2 = 0 then 12 else 4 + 2 * n.val := by
    rw [su2ChiralDoubletCount_apply, Fintype.sum_sum_type]
    simp only [card_wheelHom, wheelFluxTorusQuiver]
    rw [← Finset.sum_mul, cycle_succ_pred_sum (by omega) i, Fin.sum_univ_two]
    have hn_le : n.val ≤ 4 := Nat.lt_succ_iff.mp n.isLt
    have hmod2 : i.val % 2 = (i.val % 4) % 2 := by omega
    have hmod4 : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    (rcases hmod4 with h4 | h4 | h4 | h4 <;> simp [hmod2, h4]); all_goals omega
  refine ⟨hmem, hcnt, ?_⟩; rw [hcnt]; split_ifs
  · exact ⟨6, rfl⟩
  · exact ⟨2 + n.val, by omega⟩

/-- Counterexample to the "$2q$ gauge nodes" typo at `G2-SCFT.tex:914`: at $q = 1$, two copies
of `basicFluxTubeQuiver` have flux `(2 : ℤ) • basicFluxTubeWeight` whose $0$-th coordinate is
$-1 \neq -2$ (cannot realize $(-2^{2n}, 0^{8-2n})$ for $n \ge 1$), whereas $4 \cdot 1 = 4$
gauge nodes realize `(4 : ℤ) • basicFluxTubeWeight 0 = -2` (matching `G2-SCFT.tex:910`, Figs. 1,
21, 25, and the $4q$ $\mu_s$ walls at line 4503). -/
theorem wheelFluxTorusQuiver_two_q_counterexample :
    (2 : ℤ) • basicFluxTubeQuiver.flux = (2 : ℤ) • basicFluxTubeWeight ∧
      ((2 : ℤ) • basicFluxTubeWeight) 0 = (-1 : ℚ) ∧
      ((2 : ℤ) • basicFluxTubeWeight) 0 ≠ (-2 : ℚ) ∧
      (4 : ℤ) • basicFluxTubeWeight 0 = (-2 : ℚ) ∧
      Fintype.card (Fin (4 * 1)) = 4 ∧
      (∀ n : Fin 5, 1 ≤ n.val →
        ((2 : ℤ) • basicFluxTubeWeight) 0 ≠ (wheelFluxTorusQuiver n 1).flux 0 ∧
        (4 : ℤ) • basicFluxTubeWeight 0 = (wheelFluxTorusQuiver n 1).flux 0) ∧
      (wheelFluxTorusQuiver 4 1).flux = (4 : ℤ) • basicFluxTubeWeight := by
  refine ⟨rfl, ?_, ?_, ?_, Fintype.card_fin 4, fun n hn ↦ ?_, ?_⟩
  · simp [basicFluxTubeWeight_apply]
  · simp [basicFluxTubeWeight_apply]
  · simp [basicFluxTubeWeight_apply]; norm_num
  · have hwf : (wheelFluxTorusQuiver n 1).flux 0 = (-2 : ℚ) := by
      change (if (0 : Fin 8).val < 2 * n.val then -(2 * ((1 : ℕ) : ℚ)) else 0) = -2
      simp only [Fin.val_zero, show 0 < 2 * n.val by omega, ↓reduceIte]; norm_num
    rw [hwf]; refine ⟨by simp [basicFluxTubeWeight_apply], ?_⟩
    simp [basicFluxTubeWeight_apply]; norm_num
  · ext i
    change (if i.val < 2 * (4 : Fin 5).val then -(2 * ((1 : ℕ) : ℚ)) else 0) =
      (4 : ℤ) • basicFluxTubeWeight i
    have hi : i.val < 2 * (4 : Fin 5).val := by have := i.isLt; omega
    simp only [hi, ↓reduceIte, basicFluxTubeWeight_apply, zsmul_eq_mul]
    norm_num

/-- Number of light fundamental $SU(2)$ chiral doublets $|\mathbf{n}| = \#\{ i \mid n_i = 1 \}$
localized on $\mu_{t,\mathbf{n}}^\varepsilon$. -/
def wallChiralCount (v : evenBitVectors) : ℕ :=
  (Finset.univ.filter fun i : Fin 8 ↦ v.1 i = 1).card

theorem wallChiralCount_def (v : evenBitVectors) :
    wallChiralCount v = (Finset.univ.filter fun i : Fin 8 ↦ v.1 i = 1).card := by rfl

private theorem zmod2_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b; decide

private theorem bitVal_le_one (b : ZMod 2) : bitVal b ≤ 1 := by
  rcases zmod2_zero_or_one b with rfl | rfl <;> simp

theorem coe_wallChiralCount_eq_two_mul_bitHalfWeight (v : evenBitVectors) :
    (wallChiralCount v : ℤ) = 2 * bitHalfWeight v := by
  rw [wallChiralCount_def, Finset.card_filter, two_mul_bitHalfWeight]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_zero_or_one (v.1 i) with h | h <;> simp [h]

theorem even_wallChiralCount (v : evenBitVectors) : Even (wallChiralCount v) := by
  have h := coe_wallChiralCount_eq_two_mul_bitHalfWeight v
  exact ⟨(bitHalfWeight v).toNat, by omega⟩

private theorem prefixBitVector_four_apply_and_bitVal (i : Fin 8) :
    bitVal ((prefixBitVector 4).1 i) = 1 ∧ (prefixBitVector 4).1 i = 1 := by
  have hbv : bitVal ((prefixBitVector 4).1 i) = 1 := by
    have hsum := two_mul_bitHalfWeight (prefixBitVector 4)
    rw [bitHalfWeight_prefixBitVector] at hsum
    have hb0 := bitVal_le_one ((prefixBitVector 4).1 0)
    have hb1 := bitVal_le_one ((prefixBitVector 4).1 1)
    have hb2 := bitVal_le_one ((prefixBitVector 4).1 2)
    have hb3 := bitVal_le_one ((prefixBitVector 4).1 3)
    have hb4 := bitVal_le_one ((prefixBitVector 4).1 4)
    have hb5 := bitVal_le_one ((prefixBitVector 4).1 5)
    have hb6 := bitVal_le_one ((prefixBitVector 4).1 6)
    have hb7 := bitVal_le_one ((prefixBitVector 4).1 7)
    simp only [Fin.sum_univ_eight] at hsum
    fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; omega)
  refine ⟨hbv, ?_⟩
  rcases zmod2_zero_or_one ((prefixBitVector 4).1 i) with h0 | h1
  · rw [h0, bitVal_zero] at hbv; omega
  · exact h1

/-- Identification $\mu_{t,4} = \mu_{t,(1^8)}$ and operator identity
$\mu_{t,4} w_{\alpha_+(\mathbf{n})} = \mu_{t,(1^8)+\mathbf{n}} \mu_s \mu_{t,\mathbf{n}}$. -/
theorem wallComp_muTN_four_weylReflection_eq (v : evenBitVectors) :
    muTN 4 = muTVec (prefixBitVector 4) ∧
      wallComp (muTN 4)
        (weylReflection (affineRootPlusOfVec v)
          (integralNorm_of_mem_affineRootPlus (affineRootPlusOfVec_mem v))) =
      wallComp (muTVec (prefixBitVector 4 + v)) (wallComp muS (muTVec v)) := by
  have hmu4 : muTN 4 = muTVec (prefixBitVector 4) := by
    set g := muTVec (prefixBitVector 4)
    have hvol : ∀ (ml : ℝ) (m : Fin 8 → ℝ) (C : dp9Lattice),
        curveVolume (kahlerClass 0 ml m) ((muTN 4).carrierEquiv C) =
          curveVolume (kahlerClass 0 ml m) (g.carrierEquiv C) := fun ml m C ↦ by
      rw [← curveVolume_kahlerClass_mixedGluing_eq_muTN 4 0 ml m C]
      have hsec_eq : ∀ ml₀ : ℝ, ∀ m₀ : Fin 8 → ℝ,
          curveVolume (kahlerClass 0 ml₀ m₀) rulingSection = ml₀ := fun ml₀ m₀ ↦ by
        rw [curveVolume_rulingSection_eq, kahlerClass_apply]; simp
      refine curveVolume_eq_of_basis g.carrierEquiv.toLinearMap ?_ ?_ (fun i ↦ ?_) C
      · change curveVolume _ rulingFiber = curveVolume _ (g.carrierEquiv rulingFiber)
        rw [muTVec_carrierEquiv_rulingFiber, curveVolume_rulingFiber, curveVolume_rulingFiber]
      · change curveVolume _ rulingSection = curveVolume _ (g.carrierEquiv rulingSection)
        rw [muTVec_carrierEquiv_rulingSection, curveVolume_sub_right, curveVolume_add_right,
          hsec_eq, hsec_eq, curveVolume_zsmul_right, curveVolume_rulingFiber,
          curveVolume_sum_right]
        simp only [curveVolume_zsmul_right, curveVolume_matterCurve,
          (prefixBitVector_four_apply_and_bitVal _).1, Finset.sum_filter, Fin.sum_univ_eight]
        norm_num; ring
      · change curveVolume _ (matterCurve i) = curveVolume _ (g.carrierEquiv (matterCurve i))
        rw [muTVec_carrierEquiv_matterCurve, (prefixBitVector_four_apply_and_bitVal i).2,
          curveVolume_matterCurve]
        simp only [↓reduceIte, curveVolume_sub_right, curveVolume_rulingFiber,
          curveVolume_matterCurve, show i.val < 2 * (4 : Fin 5).val by omega]; ring
    have heq_of_c1 : ∀ C : dp9Lattice, dp9Coord (g.carrierEquiv C) 1 = 1 →
        (muTN 4).carrierEquiv C = g.carrierEquiv C := fun C hc1 ↦ by
      have h1 : dp9Coord ((muTN 4).carrierEquiv C) 1 = dp9Coord (g.carrierEquiv C) 1 :=
        Int.cast_injective (α := ℝ) (by
          simpa [curveVolume_def, realIntersection_def, kahlerClass_apply,
            Fin.sum_univ_eight] using hvol 1 0 C)
      have hm : ∀ i : Fin 8, dp9Coord ((muTN 4).carrierEquiv C) (Fin.natAdd 2 i) =
          dp9Coord (g.carrierEquiv C) (Fin.natAdd 2 i) := fun i ↦ by
        have hi := hvol 0 (Pi.single i (-1)) C
        fin_cases i <;>
          (simp only [curveVolume_def, realIntersection_def, kahlerClass_apply, toRealClass_apply,
            Fin.sum_univ_eight, Fin.natAdd] at hi ⊢; norm_num [Pi.single_apply] at hi; exact hi)
      have hnorm : dp9Lattice.integralNorm ((muTN 4).carrierEquiv C) =
          dp9Lattice.integralNorm (g.carrierEquiv C) := by
        rw [IntegralLattice.integralNorm_apply, (muTN 4).carrierEquiv_map_integralForm,
          IntegralLattice.integralNorm_apply, g.carrierEquiv_map_integralForm]
      rw [dp9Lattice_integralNorm_apply, dp9Lattice_integralNorm_apply, h1, hc1] at hnorm
      simp only [hm] at hnorm
      exact dp9Coord_eq_of_parts (by linarith) h1 hm
    have hS : (muTN 4).carrierEquiv rulingSection = g.carrierEquiv rulingSection :=
      heq_of_c1 _ (by simp [g, muTVec_carrierEquiv_rulingSection, Fin.sum_univ_eight])
    have hF : (muTN 4).carrierEquiv rulingFiber = g.carrierEquiv rulingFiber := by
      have hFS := heq_of_c1 (rulingFiber + rulingSection) (by
        simp [g, map_add, muTVec_carrierEquiv_rulingFiber, muTVec_carrierEquiv_rulingSection,
          Fin.sum_univ_eight])
      rw [map_add, map_add, hS] at hFS; exact add_right_cancel hFS
    have hM : ∀ i : Fin 8, (muTN 4).carrierEquiv (matterCurve i) =
        g.carrierEquiv (matterCurve i) := fun i ↦ by
      have hMS := heq_of_c1 (matterCurve i + rulingSection) (by
        rw [map_add, muTVec_carrierEquiv_matterCurve, (prefixBitVector_four_apply_and_bitVal i).2]
        fin_cases i <;> simp [g, muTVec_carrierEquiv_rulingSection, Fin.sum_univ_eight])
      rw [map_add, map_add, hS] at hMS; exact add_right_cancel hMS
    refine dp9Isom_ext fun x ↦ ?_
    conv_lhs => rw [eq_ruling_matter_comb x]
    conv_rhs => rw [eq_ruling_matter_comb x]
    simp only [map_add, map_zsmul, map_sum, hF, hS, hM]
  refine ⟨hmu4, ?_⟩
  rw [(weylReflection_eq_muTVec_muS_muTVec v).1, hmu4]
  simp only [wallComp_eq_mul_swap, mul_assoc, muTVec_mul]; rw [add_comm v]

/-- Concatenating $\mu_{t,4}^\varepsilon$ with $w_\alpha^\varepsilon$ yields
$\mu_{t,(1^8)+\mathbf{n}}^\varepsilon \mu_s^\varepsilon \mu_{t,\mathbf{n}}^\varepsilon$ carrying
$|(1^8) + \mathbf{n}| + |\mathbf{n}| = 8$ light chiral doublets for every $\mathbf{n} \in
\mathcal{S}$. -/
theorem wallChiralCount_prefixBitVector_four_add (v : evenBitVectors) :
    bitHalfWeight (prefixBitVector 4 + v) + bitHalfWeight v = 4 ∧
      2 * bitHalfWeight (prefixBitVector 4 + v) + 2 * bitHalfWeight v = 8 ∧
      wallChiralCount (prefixBitVector 4 + v) + wallChiralCount v = 8 := by
  have hhw : bitHalfWeight (prefixBitVector 4 + v) + bitHalfWeight v = 4 := by
    rw [bitHalfWeight_add, bitHalfWeight_prefixBitVector]
    have hsum : (∑ i : Fin 8, bitVal ((prefixBitVector 4).1 i) * bitVal (v.1 i)) =
        2 * bitHalfWeight v := by
      rw [two_mul_bitHalfWeight]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [(prefixBitVector_four_apply_and_bitVal i).1, one_mul]
    rw [hsum]; change (4 : ℤ) + bitHalfWeight v - 2 * bitHalfWeight v + bitHalfWeight v = 4; ring
  have hc1 := coe_wallChiralCount_eq_two_mul_bitHalfWeight (prefixBitVector 4 + v)
  have hc2 := coe_wallChiralCount_eq_two_mul_bitHalfWeight v
  exact ⟨hhw, by linarith, by omega⟩

/-- Integrating out massive conjugate chiral pairs when merging $\mu_{t,\mathbf{u}}^\varepsilon$
and $\mu_{t,\mathbf{v}}^\varepsilon$ into $\mu_{t,\mathbf{u}+\mathbf{v}}^\varepsilon$. -/
theorem wallChiralCount_add_integrating_out (u v : evenBitVectors) :
    wallChiralCount (u + v) +
        2 * (Finset.univ.filter fun i : Fin 8 ↦ u.1 i = 1 ∧ v.1 i = 1).card =
      wallChiralCount u + wallChiralCount v := by
  apply Nat.cast_injective (R := ℤ); push_cast
  rw [coe_wallChiralCount_eq_two_mul_bitHalfWeight, coe_wallChiralCount_eq_two_mul_bitHalfWeight,
    coe_wallChiralCount_eq_two_mul_bitHalfWeight, bitHalfWeight_add, Finset.card_filter]
  push_cast
  have hoverlap : (∑ i : Fin 8, (if u.1 i = 1 ∧ v.1 i = 1 then (1 : ℤ) else 0)) =
      ∑ i : Fin 8, bitVal (u.1 i) * bitVal (v.1 i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rcases zmod2_zero_or_one (u.1 i) with hu | hu <;>
        rcases zmod2_zero_or_one (v.1 i) with hv | hv <;> simp [hu, hv]
  rw [hoverlap]; ring

/-- General flux-torus quiver gauge theory with $K$ compact $SU(2)$ gauge intervals carrying
$\mu_{t,\mathbf{n}_k}^\varepsilon$ ($\mathbf{n}_k \in \mathcal{S}$). -/
@[expose]
def generalFluxTorusQuiver (K : ℕ) (walls : Fin K → evenBitVectors)
    (fluxVec : Fin 8 → ℚ) : QuiverGaugeTheory (Fin K ⊕ Fin 8) where
  Hom u v := Fin <|
    match u, v with
    | Sum.inl k, Sum.inl l => if (k.val + 1) % K = l.val then 1 else 0
    | Sum.inl k, Sum.inr i => if (walls k).1 i = 1 then 1 else 0
    | _, _ => 0
  nodeRank
    | Sum.inl _ => 2
    | Sum.inr _ => 1
  isGauge
    | Sum.inl _ => true
    | Sum.inr _ => false
  flux := fluxVec

instance instFintypeGeneralTorusHom (K : ℕ) (walls : Fin K → evenBitVectors)
    (fluxVec : Fin 8 → ℚ) (u v : Fin K ⊕ Fin 8) :
    Fintype ((generalFluxTorusQuiver K walls fluxVec).Hom u v) :=
  Fin.fintype _

private theorem card_generalTorusHom (K : ℕ) (walls : Fin K → evenBitVectors)
    (fluxVec : Fin 8 → ℚ) (u v : Fin K ⊕ Fin 8)
    [inst : Fintype ((generalFluxTorusQuiver K walls fluxVec).Hom u v)] :
    @Fintype.card ((generalFluxTorusQuiver K walls fluxVec).Hom u v) inst =
      match u, v with
      | Sum.inl k, Sum.inl l => if (k.val + 1) % K = l.val then 1 else 0
      | Sum.inl k, Sum.inr i => if (walls k).1 i = 1 then 1 else 0
      | _, _ => 0 :=
  @card_fin_inst _ inst

/-- Vanishing Witten global $SU(2)$ anomaly for every general domain-wall flux-torus quiver
($K \ge 1$). -/
theorem even_su2ChiralDoubletCount_generalFluxTorus {K : ℕ} (hK : 1 ≤ K)
    (walls : Fin K → evenBitVectors) (fluxVec : Fin 8 → ℚ) (k : Fin K) :
    su2ChiralDoubletCount (generalFluxTorusQuiver K walls fluxVec) (Sum.inl k) =
        4 + wallChiralCount (walls k) ∧
      Even (su2ChiralDoubletCount (generalFluxTorusQuiver K walls fluxVec) (Sum.inl k)) := by
  have hcnt : su2ChiralDoubletCount (generalFluxTorusQuiver K walls fluxVec) (Sum.inl k) =
      4 + wallChiralCount (walls k) := by
    rw [su2ChiralDoubletCount_apply, Fintype.sum_sum_type]
    simp only [card_generalTorusHom, generalFluxTorusQuiver]
    rw [← Finset.sum_mul, cycle_succ_pred_sum hK k, wallChiralCount_def, Finset.card_filter]
    simp
  exact ⟨hcnt, hcnt ▸ Even.add ⟨2, rfl⟩ (even_wallChiralCount (walls k))⟩

/-! ### 4. Monodromy Homomorphism and the 5-Step Flux-Torus Recipe -/

@[local simp]
private theorem fluxMonodromy_zero : fluxMonodromy 0 affineE8Submodule.zero_mem = 1 :=
  dp9Isom_ext fun x ↦ by rw [fluxMonodromy_carrierEquiv_apply, dp9Isom_one_carrierEquiv]; simp

private theorem fluxMonodromy_congr {g₁ g₂ : dp9Lattice} (h : g₁ = g₂)
    (hg₁ : g₁ ∈ affineE8Submodule) (hg₂ : g₂ ∈ affineE8Submodule) :
    fluxMonodromy g₁ hg₁ = fluxMonodromy g₂ hg₂ := by subst h; rfl

private theorem fluxMonodromy_add {g₁ g₂ : dp9Lattice} (hg₁ : g₁ ∈ affineE8Submodule)
    (hg₂ : g₂ ∈ affineE8Submodule) :
    fluxMonodromy (g₁ + g₂) (affineE8Submodule.add_mem hg₁ hg₂) =
      fluxMonodromy g₁ hg₁ * fluxMonodromy g₂ hg₂ := by
  obtain ⟨_, k₁, hk₁⟩ := IntegralLattice.mem_evenOrthogonal_iff.mp
    (mem_evenOrthogonal_ellipticFiber_of_mem_affineE8 hg₁)
  obtain ⟨hEg₂, k₂, hk₂⟩ := IntegralLattice.mem_evenOrthogonal_iff.mp
    (mem_evenOrthogonal_ellipticFiber_of_mem_affineE8 hg₂)
  have hnorm12 : dp9Lattice.integralNorm (g₁ + g₂) =
      2 * (k₁ + dp9Lattice.integralForm g₁ g₂ + k₂) := by
    rw [IntegralLattice.integralNorm_apply]
    simp only [map_add, LinearMap.add_apply, ← IntegralLattice.integralNorm_apply,
      dp9Lattice.isSymm_integralForm.eq g₂ g₁, hk₁, hk₂]; ring
  have hd1 : dp9Lattice.integralNorm g₁ / 2 = k₁ := by omega
  have hd2 : dp9Lattice.integralNorm g₂ / 2 = k₂ := by omega
  have hd12 : dp9Lattice.integralNorm (g₁ + g₂) / 2 =
      k₁ + dp9Lattice.integralForm g₁ g₂ + k₂ := by omega
  apply dp9Isom_ext; intro x
  rw [dp9Isom_mul_carrierEquiv, fluxMonodromy_carrierEquiv_apply,
    fluxMonodromy_carrierEquiv_apply g₁, fluxMonodromy_carrierEquiv_apply g₂, hd1, hd2, hd12]
  have hg₁E : dp9Lattice.integralForm g₁ ellipticFiber = 0 :=
    (mem_affineE8Submodule_iff g₁).mp hg₁
  have hEy : dp9Lattice.integralForm ellipticFiber
      (x + dp9Lattice.integralForm g₂ x • ellipticFiber -
        dp9Lattice.integralForm ellipticFiber x • g₂ -
        (k₂ * dp9Lattice.integralForm ellipticFiber x) • ellipticFiber) =
      dp9Lattice.integralForm ellipticFiber x := by simp [hEg₂]
  have hg₁y : dp9Lattice.integralForm g₁
      (x + dp9Lattice.integralForm g₂ x • ellipticFiber -
        dp9Lattice.integralForm ellipticFiber x • g₂ -
        (k₂ * dp9Lattice.integralForm ellipticFiber x) • ellipticFiber) =
      dp9Lattice.integralForm g₁ x -
        dp9Lattice.integralForm ellipticFiber x * dp9Lattice.integralForm g₁ g₂ := by simp [hg₁E]
  rw [hEy, hg₁y, map_add, LinearMap.add_apply, smul_add]
  set a₁ := dp9Lattice.integralForm g₁ x; set a₂ := dp9Lattice.integralForm g₂ x
  set b := dp9Lattice.integralForm ellipticFiber x; set c := dp9Lattice.integralForm g₁ g₂
  have hE_coeff : a₂ • ellipticFiber - (k₂ * b) • ellipticFiber + (a₁ - b * c) • ellipticFiber -
      (k₁ * b) • ellipticFiber =
      (a₁ + a₂) • ellipticFiber - ((k₁ + c + k₂) * b) • ellipticFiber := by
    rw [← sub_smul, ← add_smul, ← sub_smul, ← sub_smul]; congr 1; ring
  exact (calc
    x + a₂ • ellipticFiber - b • g₂ - (k₂ * b) • ellipticFiber + (a₁ - b * c) • ellipticFiber -
        b • g₁ - (k₁ * b) • ellipticFiber =
      x - (b • g₁ + b • g₂) +
        (a₂ • ellipticFiber - (k₂ * b) • ellipticFiber + (a₁ - b * c) • ellipticFiber -
          (k₁ * b) • ellipticFiber) := by abel
    _ = x + (a₁ + a₂) • ellipticFiber - (b • g₁ + b • g₂) -
          ((k₁ + c + k₂) * b) • ellipticFiber := by rw [hE_coeff]; abel).symm

/-- Non-triviality and infinite order of $\mathcal{M}[2\gamma]$ for non-zero $\gamma \in
\Lambda_{E_8}$. -/
theorem fluxMonodromy_ne_one_of_ne_zero {γ : dp9Lattice} (hγ : γ ∈ e8Submodule) (hne : γ ≠ 0) :
    fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ) ≠ 1 ∧
      ¬ IsOfFinOrder (fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ)) := by
  have hnot_one : ∀ {g : dp9Lattice} (hg : g ∈ e8Submodule), g ≠ 0 →
      fluxMonodromy g (e8Submodule_le_affineE8Submodule hg) ≠ 1 := fun {g} hg hg_ne h1 ↦ by
    obtain ⟨_, hgσ⟩ := (mem_e8Submodule_iff g).mp hg
    have hact := congrArg (fun f : IntegralLattice.Isometry dp9Lattice dp9Lattice ↦
      f.carrierEquiv zeroSection) h1
    rw [dp9Isom_one_carrierEquiv, fluxMonodromy_carrierEquiv_apply,
      integralForm_ellipticFiber_zeroSection, hgσ] at hact
    simp only [zero_smul, add_zero, one_smul, mul_one] at hact
    set m := dp9Lattice.integralNorm g / 2
    have hsub : g + m • ellipticFiber = 0 := by
      calc g + m • ellipticFiber = zeroSection - (zeroSection - g - m • ellipticFiber) := by abel
        _ = zeroSection - zeroSection := by rw [hact]
        _ = 0 := sub_self _
    have hg_eq : g = (-m) • ellipticFiber :=
      eq_neg_of_add_eq_zero_left hsub ▸ (neg_smul m ellipticFiber).symm
    have hm0 : m = 0 := by
      have h0 := hgσ
      rw [hg_eq, map_zsmul, LinearMap.smul_apply, integralForm_ellipticFiber_zeroSection,
        zsmul_eq_mul, mul_one, Int.cast_id] at h0; linarith
    exact hg_ne (by rw [hg_eq, hm0, neg_zero, zero_smul])
  refine ⟨hnot_one hγ hne, ?_⟩
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨k, hk_pos, hk_eq⟩
  have hpow : ∀ n : ℕ, fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ) ^ n =
      fluxMonodromy (n • γ) (e8Submodule_le_affineE8Submodule (e8Submodule.nsmul_mem hγ n)) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← fluxMonodromy_add]
      exact fluxMonodromy_congr (succ_nsmul γ n).symm _ _
  rw [hpow k] at hk_eq
  refine hnot_one (e8Submodule.nsmul_mem hγ k) (fun h0 ↦ hne ?_) hk_eq
  apply dp9Coord.injective; ext j
  have hj := congr_fun (congrArg dp9Coord h0) j
  simp only [map_nsmul, map_zero, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at hj ⊢
  rcases mul_eq_zero.mp hj with hk0 | hcj
  · omega
  · exact hcj

/-- Simplified action $\mathcal{M}[2\gamma](\delta) = \delta + (\gamma \cdot \delta) E$ on
$\Lambda_{E_8}$ and fixed-sublattice characterization. -/
theorem fluxMonodromy_apply_and_fixed_iff {γ δ : dp9Lattice} (hγ : γ ∈ e8Submodule)
    (hδ : δ ∈ e8Submodule) :
    let hγ_aff := e8Submodule_le_affineE8Submodule hγ
    (fluxMonodromy γ hγ_aff).carrierEquiv δ =
        δ + dp9Lattice.integralForm γ δ • ellipticFiber ∧
      ((fluxMonodromy γ hγ_aff).carrierEquiv δ = δ ↔
        dp9Lattice.integralForm (2 • γ) δ = 0) ∧
      ((fluxMonodromy γ hγ_aff).carrierEquiv δ = δ ↔
        ∑ i : Fin 8, weightMap (2 • γ) i * weightMap δ i = 0) := by
  dsimp only
  have hEδ : dp9Lattice.integralForm ellipticFiber δ = 0 := by
    rw [dp9Lattice.isSymm_integralForm.eq, (mem_e8Submodule_iff δ).mp hδ |>.1]
  have hact : (fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ)).carrierEquiv δ =
      δ + dp9Lattice.integralForm γ δ • ellipticFiber := by
    rw [fluxMonodromy_carrierEquiv_apply, hEδ]; simp
  have hfix : (fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ)).carrierEquiv δ = δ ↔
      dp9Lattice.integralForm γ δ = 0 := by
    rw [hact]
    refine ⟨fun h ↦ ?_, fun h0 ↦ by rw [h0, zero_smul, add_zero]⟩
    have hsmul : dp9Lattice.integralForm γ δ • ellipticFiber = 0 := by
      simpa using congrArg (fun x ↦ x - δ) h
    have hc0 : dp9Coord (dp9Lattice.integralForm γ δ • ellipticFiber) 0 = 0 := by rw [hsmul]; simp
    simp only [map_zsmul, Pi.smul_apply, dp9Coord_ellipticFiber, smul_eq_mul] at hc0
    norm_num at hc0; exact hc0
  have hortho : dp9Lattice.integralForm γ δ = 0 ↔ dp9Lattice.integralForm (2 • γ) δ = 0 := by
    rw [two_nsmul, map_add, LinearMap.add_apply]; omega
  have hdot : dp9Lattice.integralForm (2 • γ) δ = 0 ↔
      ∑ i : Fin 8, weightMap (2 • γ) i * weightMap δ i = 0 := by
    rw [weightMap_dot_of_mem_affineE8
      (e8Submodule_le_affineE8Submodule (e8Submodule.nsmul_mem hγ 2))
      (e8Submodule_le_affineE8Submodule hδ), neg_eq_zero, Int.cast_eq_zero]
  exact ⟨hact, hfix.trans hortho, (hfix.trans hortho).trans hdot⟩

theorem integralNorm_of_mem_e8RootSet {α : dp9Lattice}
    (hα : α ∈ e8RootPlus ∪ e8RootMinus) : dp9Lattice.integralNorm α = -2 := by
  rcases hα with h | h
  · exact ((mem_e8RootPlus_iff α).mp h).2.1
  · exact ((mem_e8RootMinus_iff α).mp h).2.1

theorem mem_e8Submodule_of_mem_e8RootSet {α : dp9Lattice}
    (hα : α ∈ e8RootPlus ∪ e8RootMinus) : α ∈ e8Submodule := by
  rcases hα with h | h
  · exact ((mem_e8RootPlus_iff α).mp h).1
  · exact ((mem_e8RootMinus_iff α).mp h).1

/-- Elementary domain-wall sequence $\mathcal{D}[2\alpha]$ for $\alpha \in R_+ \cup R_-$. -/
noncomputable def rootBlockWalls (α : dp9Lattice) (hα : α ∈ e8RootPlus ∪ e8RootMinus) :
    List (IntegralLattice.Isometry dp9Lattice dp9Lattice) :=
  let w := weylReflection α (integralNorm_of_mem_e8RootSet hα)
  if dp9Lattice.integralForm α rulingFiber = 1 then [muTN 4, w, muTN 4, w]
  else [w, muTN 4, w, muTN 4]

/-- Circle-closing monodromy $(\mathcal{D}[2\alpha])^{-1} = \mathcal{M}[2\alpha]$. -/
theorem stackWalls_rootBlockWalls_inv {α : dp9Lattice} (hα : α ∈ e8RootPlus ∪ e8RootMinus) :
    (stackWalls (rootBlockWalls α hα))⁻¹ =
      fluxMonodromy α
        (e8Submodule_le_affineE8Submodule (mem_e8Submodule_of_mem_e8RootSet hα)) := by
  have hinv_list : ∀ u ∈ rootBlockWalls α hα, u * u = 1 := fun u hu ↦ by
    unfold rootBlockWalls at hu; split_ifs at hu <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hu;
        rcases hu with rfl | rfl | rfl | rfl;
        all_goals first | exact muTN_mul_self 4 | exact weylReflection_mul_self _ _)
  rw [stackWalls_inv_eq_reverse_of_involutive _ hinv_list]
  rcases hα with hplus | hminus
  · obtain ⟨hE8, hnorm, hF⟩ := (mem_e8RootPlus_iff α).mp hplus
    have haff : α ∈ affineRootPlus :=
      (mem_affineRootPlus_iff α).mpr ⟨e8Submodule_le_affineE8Submodule hE8, hnorm, hF⟩
    have hdef : rootBlockWalls α (Or.inl hplus) =
        [muTN 4, weylReflection α hnorm, muTN 4, weylReflection α hnorm] := by
      simp [rootBlockWalls, hF]
    rw [hdef]
    change stackWalls [weylReflection α hnorm, muTN 4, weylReflection α hnorm, muTN 4] = _
    rw [← wallComp_weylReflection_muTN_four_sq haff, sq]
    simp [stackWalls_cons, wallComp_eq_mul_swap, mul_assoc]
  · obtain ⟨hE8, hnorm, hF⟩ := (mem_e8RootMinus_iff α).mp hminus
    have haff : α ∈ affineRootMinus :=
      (mem_affineRootMinus_iff α).mpr ⟨e8Submodule_le_affineE8Submodule hE8, hnorm, hF⟩
    have hdef : rootBlockWalls α (Or.inr hminus) =
        [weylReflection α hnorm, muTN 4, weylReflection α hnorm, muTN 4] := by
      simp [rootBlockWalls, show dp9Lattice.integralForm α rulingFiber ≠ 1 by omega]
    rw [hdef]
    change stackWalls [muTN 4, weylReflection α hnorm, muTN 4, weylReflection α hnorm] = _
    rw [← wallComp_muTN_four_weylReflection_sq haff, sq]
    simp [stackWalls_cons, wallComp_eq_mul_swap, mul_assoc]

/-- Concatenated domain-wall stack $\mathcal{D}[\mathcal{F}] = \prod_k \mathcal{D}[2\alpha_k]$. -/
noncomputable def concatRootBlockWalls :
    (roots : List dp9Lattice) → (∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) →
      List (IntegralLattice.Isometry dp9Lattice dp9Lattice)
  | [], _ => []
  | α :: rs, h =>
      rootBlockWalls α (h α (List.mem_cons_self ..)) ++
        concatRootBlockWalls rs (fun β hβ ↦ h β (List.mem_cons_of_mem α hβ))

/-- `(pre, mid, post)` octet triple decomposing $\mathcal{D}[2\alpha]$ into
$\mu_{t,\mathrm{post}} \mu_s \mu_{t,\mathrm{mid}} \mu_s \mu_{t,\mathrm{pre}}$ under `stackWalls`. -/
noncomputable def rootBlockTriple (α : dp9Lattice) (hα : α ∈ e8RootPlus ∪ e8RootMinus) :
    evenBitVectors × evenBitVectors × evenBitVectors :=
  if hF : dp9Lattice.integralForm α rulingFiber = 1 then
    let v := affineRootPlusEquiv.symm ⟨α, (mem_affineRootPlus_iff α).mpr
      ⟨e8Submodule_le_affineE8Submodule (mem_e8Submodule_of_mem_e8RootSet hα),
        integralNorm_of_mem_e8RootSet hα, hF⟩⟩
    (prefixBitVector 4 + v, prefixBitVector 4, v)
  else
    have hFm : dp9Lattice.integralForm α rulingFiber = -1 := by
      rcases hα with hp | hm
      · exact absurd ((mem_e8RootPlus_iff α).mp hp).2.2 hF
      · exact ((mem_e8RootMinus_iff α).mp hm).2.2
    -- `affineRootMinusEquiv.symm ⟨α, _⟩` is defined as `affineRootPlusEquiv.symm ⟨-α, _⟩`,
    -- and `coe_affineRootPlusEquiv` is the exported public API lemma.
    let v := affineRootPlusEquiv.symm ⟨-α, (mem_affineRootPlus_iff (-α)).mpr
      ⟨affineE8Submodule.neg_mem
          (e8Submodule_le_affineE8Submodule (mem_e8Submodule_of_mem_e8RootSet hα)),
        by rw [IntegralLattice.integralNorm_neg, integralNorm_of_mem_e8RootSet hα],
        by simp [hFm]⟩⟩
    (v, prefixBitVector 4, prefixBitVector 4 + v)

/-- List of `(pre, mid, post)` binary-octet triples for a list of roots in $R_+ \cup R_-$. -/
noncomputable def rootTripleList :
    (roots : List dp9Lattice) → (∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) →
      List (evenBitVectors × evenBitVectors × evenBitVectors)
  | [], _ => []
  | α :: rs, h =>
      rootBlockTriple α (h α (List.mem_cons_self ..)) ::
        rootTripleList rs (fun β hβ ↦ h β (List.mem_cons_of_mem α hβ))

/-- Cyclically merges adjacent $\mu_{t,\mathbf{n}}$ domain walls mod $2$ around the circle,
producing the $2k$-octet alternating list from $k$ `(pre, mid, post)` triples. -/
def mergeRootTriples (firstPre : evenBitVectors) :
    List (evenBitVectors × evenBitVectors × evenBitVectors) → List evenBitVectors
  | [] => []
  | [(_, mid, post)] => [mid, post + firstPre]
  | (_, mid, post) :: (pre', mid', post') :: rest =>
      mid :: (post + pre') :: mergeRootTriples firstPre ((pre', mid', post') :: rest)

/-- Binary octets $\mathbf{n}_m \in \mathcal{S}$ on the $2 \cdot \mathrm{length}(\mathrm{roots})$
compact $SU(2)$ gauge intervals obtained by cyclically merging adjacent $\mu_{t,\mathbf{n}}$
walls mod $2$ in $\mathcal{D}[\mathcal{F}]$. -/
noncomputable def concatRootBlockBitVectors (roots : List dp9Lattice)
    (hroots : ∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) : List evenBitVectors :=
  match roots with
  | [] => []
  | α :: rs =>
      let pre₀ := (rootBlockTriple α (hroots α (List.mem_cons_self ..))).1
      mergeRootTriples pre₀ (rootTripleList (α :: rs) hroots)

/-- Alternating sequence of $\mu_s$ and $\mu_{t,\mathbf{n}_m}$ domain walls for a list of
even binary octets. -/
noncomputable def alternatingWalls :
    List evenBitVectors → List (IntegralLattice.Isometry dp9Lattice dp9Lattice)
  | [] => []
  | v :: vs => [muS, muTVec v] ++ alternatingWalls vs

theorem list_sum_mem_e8Submodule (roots : List dp9Lattice)
    (hroots : ∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) : roots.sum ∈ e8Submodule := by
  induction roots with
  | nil => exact e8Submodule.zero_mem
  | cons α rs ih =>
    rw [List.sum_cons]
    exact e8Submodule.add_mem
      (mem_e8Submodule_of_mem_e8RootSet (hroots α (List.mem_cons_self ..)))
      (ih fun β hβ ↦ hroots β (List.mem_cons_of_mem α hβ))

/-- Concatenating $\mathcal{D}[2\alpha_k]$ blocks produces circle-closing monodromy
$\mathcal{M}[\sum_k 2\alpha_k]$. -/
theorem stackWalls_concatRootBlockWalls_inv (roots : List dp9Lattice)
    (hroots : ∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) :
    (stackWalls (concatRootBlockWalls roots hroots))⁻¹ =
      fluxMonodromy roots.sum
        (e8Submodule_le_affineE8Submodule (list_sum_mem_e8Submodule roots hroots)) := by
  induction roots with
  | nil => simp [concatRootBlockWalls]
  | cons α rs ih =>
    have hα := hroots α (List.mem_cons_self ..)
    have hrs : ∀ β ∈ rs, β ∈ e8RootPlus ∪ e8RootMinus :=
      fun β hβ ↦ hroots β (List.mem_cons_of_mem α hβ)
    change (stackWalls (rootBlockWalls α hα ++ concatRootBlockWalls rs hrs))⁻¹ = _
    rw [stackWalls_append, wallComp_eq_mul_swap, mul_inv_rev, stackWalls_rootBlockWalls_inv hα,
      ih hrs, ← fluxMonodromy_add]
    simp [List.sum_cons]

private theorem length_rootTripleList (roots : List dp9Lattice)
    (hroots : ∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) :
    (rootTripleList roots hroots).length = roots.length := by
  induction roots with
  | nil => rfl
  | cons α rs ih =>
    simp only [rootTripleList, List.length_cons]
    exact congrArg Nat.succ (ih fun β hβ ↦ hroots β (List.mem_cons_of_mem α hβ))

private theorem length_mergeRootTriples (firstPre : evenBitVectors)
    (ts : List (evenBitVectors × evenBitVectors × evenBitVectors)) :
    (mergeRootTriples firstPre ts).length = 2 * ts.length := by
  match ts with
  | [] => rfl
  | [(_, _, _)] => rfl
  | (_, _, _) :: (pre', mid', post') :: rest =>
    simp only [mergeRootTriples, List.length_cons]
    rw [length_mergeRootTriples firstPre ((pre', mid', post') :: rest)]
    simp only [List.length_cons]
    omega

theorem length_concatRootBlockBitVectors (roots : List dp9Lattice)
    (hroots : ∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) :
    (concatRootBlockBitVectors roots hroots).length = 2 * roots.length := by
  cases roots with
  | nil => rfl
  | cons α rs =>
    simp only [concatRootBlockBitVectors]
    rw [length_mergeRootTriples, length_rootTripleList]

private theorem evenBitVectors_add_self (v : evenBitVectors) : v + v = 0 := by
  ext i; change v.1 i + v.1 i = 0; generalize v.1 i = b; fin_cases b <;> decide

private theorem stackWalls_rootBlockWalls_eq_triple (α : dp9Lattice)
    (hα : α ∈ e8RootPlus ∪ e8RootMinus) :
    let t := rootBlockTriple α hα
    stackWalls (rootBlockWalls α hα) =
      muTVec t.2.2 * muS * muTVec t.2.1 * muS * muTVec t.1 := by
  by_cases hF : dp9Lattice.integralForm α rulingFiber = 1
  · have haff : α ∈ affineRootPlus := (mem_affineRootPlus_iff α).mpr
      ⟨e8Submodule_le_affineE8Submodule (mem_e8Submodule_of_mem_e8RootSet hα),
        integralNorm_of_mem_e8RootSet hα, hF⟩
    set v := affineRootPlusEquiv.symm ⟨α, haff⟩
    have hv : affineRootPlusOfVec v = α := by
      rw [← coe_affineRootPlusEquiv v]
      exact congrArg Subtype.val (affineRootPlusEquiv.apply_symm_apply ⟨α, haff⟩)
    have hw : weylReflection α (integralNorm_of_mem_e8RootSet hα) =
        muTVec v * muS * muTVec v := by
      have heq : ∀ (r : dp9Lattice) (hr : dp9Lattice.integralNorm r = -2),
          r = affineRootPlusOfVec v → weylReflection r hr = muTVec v * muS * muTVec v := by
        rintro r hr rfl; exact (weylReflection_eq_muTVec_muS_muTVec v).1
      exact heq α _ hv.symm
    have ht : rootBlockTriple α hα = (prefixBitVector 4 + v, prefixBitVector 4, v) := by
      simp only [rootBlockTriple, hF, ↓reduceDIte]; rfl
    rw [ht]
    simp only [rootBlockWalls, hF, ↓reduceIte, hw, muTN_eq_muTVec, stackWalls_cons,
      stackWalls_nil, wallComp_eq_mul_swap, one_mul, mul_assoc]
    have hmid : muTVec v * muTVec (prefixBitVector 4) * muTVec v =
        muTVec (prefixBitVector 4) := by
      rw [muTVec_mul, muTVec_mul,
        show v + prefixBitVector 4 + v = (v + v) + prefixBitVector 4 by abel,
        evenBitVectors_add_self, zero_add]
    have hright : muTVec v * muTVec (prefixBitVector 4) = muTVec (prefixBitVector 4 + v) := by
      rw [muTVec_mul, add_comm]
    conv_rhs => rw [← hmid, ← hright]
    simp only [mul_assoc]
  · have hFm : dp9Lattice.integralForm α rulingFiber = -1 := by
      rcases hα with hp | hm
      · exact absurd ((mem_e8RootPlus_iff α).mp hp).2.2 hF
      · exact ((mem_e8RootMinus_iff α).mp hm).2.2
    have hneg_aff : -α ∈ affineRootPlus := (mem_affineRootPlus_iff (-α)).mpr
      ⟨affineE8Submodule.neg_mem
          (e8Submodule_le_affineE8Submodule (mem_e8Submodule_of_mem_e8RootSet hα)),
        by rw [IntegralLattice.integralNorm_neg, integralNorm_of_mem_e8RootSet hα],
        by simp [hFm]⟩
    set v := affineRootPlusEquiv.symm ⟨-α, hneg_aff⟩
    have hv : -affineRootPlusOfVec v = α := by
      rw [← coe_affineRootPlusEquiv v]
      have h := congrArg Subtype.val (affineRootPlusEquiv.apply_symm_apply ⟨-α, hneg_aff⟩)
      change (affineRootPlusEquiv v).1 = -α at h
      rw [h, neg_neg]
    have hw : weylReflection α (integralNorm_of_mem_e8RootSet hα) =
        muTVec v * muS * muTVec v := by
      have heq : ∀ (r : dp9Lattice) (hr : dp9Lattice.integralNorm r = -2),
          r = -affineRootPlusOfVec v → weylReflection r hr = muTVec v * muS * muTVec v := by
        rintro r hr rfl
        rw [weylReflection_neg]
        exact (weylReflection_eq_muTVec_muS_muTVec v).1
      exact heq α _ hv.symm
    have ht : rootBlockTriple α hα = (v, prefixBitVector 4, prefixBitVector 4 + v) := by
      simp only [rootBlockTriple, hF, ↓reduceDIte]; rfl
    rw [ht]
    simp only [rootBlockWalls, hF, ↓reduceIte, hw, muTN_eq_muTVec, stackWalls_cons,
      stackWalls_nil, wallComp_eq_mul_swap, one_mul, mul_assoc]
    have hmid : muTVec v * muTVec (prefixBitVector 4) * muTVec v =
        muTVec (prefixBitVector 4) := by
      rw [muTVec_mul, muTVec_mul,
        show v + prefixBitVector 4 + v = (v + v) + prefixBitVector 4 by abel,
        evenBitVectors_add_self, zero_add]
    have hleft : muTVec (prefixBitVector 4) * muTVec v = muTVec (prefixBitVector 4 + v) :=
      muTVec_mul _ _
    conv_rhs => rw [← hmid, ← hleft]
    simp only [mul_assoc]

private noncomputable def stackTripleWalls :
    List (evenBitVectors × evenBitVectors × evenBitVectors) →
      IntegralLattice.Isometry dp9Lattice dp9Lattice
  | [] => 1
  | t :: ts => stackTripleWalls ts * (muTVec t.2.2 * muS * muTVec t.2.1 * muS * muTVec t.1)

private theorem stackWalls_concatRootBlockWalls_eq_triple (roots : List dp9Lattice)
    (hroots : ∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) :
    stackWalls (concatRootBlockWalls roots hroots) =
      stackTripleWalls (rootTripleList roots hroots) := by
  induction roots with
  | nil => simp [concatRootBlockWalls, rootTripleList, stackTripleWalls]
  | cons α rs ih =>
    have hα := hroots α (List.mem_cons_self ..)
    have hrs : ∀ β ∈ rs, β ∈ e8RootPlus ∪ e8RootMinus :=
      fun β hβ ↦ hroots β (List.mem_cons_of_mem α hβ)
    change stackWalls (rootBlockWalls α hα ++ concatRootBlockWalls rs hrs) =
      stackTripleWalls (rootTripleList rs hrs) * _
    rw [stackWalls_append, wallComp_eq_mul_swap, ih hrs, stackWalls_rootBlockWalls_eq_triple α hα]

private theorem stackWalls_alternatingWalls_mergeRootTriples (firstPre : evenBitVectors)
    (t : evenBitVectors × evenBitVectors × evenBitVectors)
    (rest : List (evenBitVectors × evenBitVectors × evenBitVectors)) :
    stackWalls (alternatingWalls (mergeRootTriples firstPre (t :: rest))) =
      muTVec firstPre * stackTripleWalls (t :: rest) * muTVec t.1 := by
  induction rest generalizing t with
  | nil =>
    rcases t with ⟨pre, mid, post⟩
    simp only [mergeRootTriples, alternatingWalls, List.append_nil, stackTripleWalls, one_mul,
      stackWalls_append, stackWalls_cons, stackWalls_nil, wallComp_eq_mul_swap, one_mul]
    calc
      muTVec (post + firstPre) * muS * (muTVec mid * muS)
        = (muTVec firstPre * muTVec post) * muS * muTVec mid * muS *
            (muTVec pre * muTVec pre) := by
          rw [muTVec_mul_self, mul_one, muTVec_mul, add_comm firstPre post]
          simp only [mul_assoc]
      _ = muTVec firstPre * (muTVec post * muS * muTVec mid * muS * muTVec pre) *
            muTVec pre := by
          simp only [mul_assoc]
  | cons t' rest' ih =>
    rcases t with ⟨pre, mid, post⟩
    have ih' := ih t'
    simp only [mergeRootTriples, alternatingWalls, stackWalls_append, stackWalls_cons,
      stackWalls_nil, wallComp_eq_mul_swap, one_mul] at ih' ⊢
    rw [ih']
    simp only [stackTripleWalls]
    have hmerge : muTVec t'.1 * muTVec (post + t'.1) = muTVec post := by
      rw [muTVec_mul, show t'.1 + (post + t'.1) = (t'.1 + t'.1) + post by abel,
        evenBitVectors_add_self, zero_add]
    have hkill : muTVec pre * muTVec pre = 1 := muTVec_mul_self pre
    calc
      muTVec firstPre * (stackTripleWalls rest' *
          (muTVec t'.2.2 * muS * muTVec t'.2.1 * muS * muTVec t'.1)) *
          muTVec t'.1 * (muTVec (post + t'.1) * muS) * (muTVec mid * muS)
        = muTVec firstPre * (stackTripleWalls rest' *
            (muTVec t'.2.2 * muS * muTVec t'.2.1 * muS * muTVec t'.1)) *
            ((muTVec t'.1 * muTVec (post + t'.1)) * muS * muTVec mid * muS) := by
          simp only [mul_assoc]
      _ = muTVec firstPre * (stackTripleWalls rest' *
            (muTVec t'.2.2 * muS * muTVec t'.2.1 * muS * muTVec t'.1)) *
            (muTVec post * muS * muTVec mid * muS * (muTVec pre * muTVec pre)) := by
          rw [hmerge, hkill, mul_one]
      _ = muTVec firstPre * (stackTripleWalls rest' *
            (muTVec t'.2.2 * muS * muTVec t'.2.1 * muS * muTVec t'.1) *
            (muTVec post * muS * muTVec mid * muS * muTVec pre)) * muTVec pre := by
          simp only [mul_assoc]

/-- Cyclically merging adjacent $\mu_{t,\mathbf{n}}$ walls mod $2$ conjugates the concatenated
block product $\mathcal{D}[\mathcal{F}]$ by the initial boundary $\mu_{t,\mathrm{pre}_0}$ into
the $2k$-interval alternating stack $\prod_m (\mu_s \mu_{t,\mathbf{n}_m})$, and conjugates the
inverse monodromy cleanly by $\mu_{t,\mathrm{pre}_0}$. -/
theorem stackWalls_alternatingWalls_concatRootBlockBitVectors
    (α : dp9Lattice) (rs : List dp9Lattice)
    (hroots : ∀ β ∈ α :: rs, β ∈ e8RootPlus ∪ e8RootMinus) :
    let pre₀ := (rootBlockTriple α (hroots α (List.mem_cons_self ..))).1
    muTVec pre₀ * stackWalls (concatRootBlockWalls (α :: rs) hroots) * muTVec pre₀ =
        stackWalls (alternatingWalls (concatRootBlockBitVectors (α :: rs) hroots)) ∧
      (stackWalls (alternatingWalls (concatRootBlockBitVectors (α :: rs) hroots)))⁻¹ =
        muTVec pre₀ *
          fluxMonodromy (α :: rs).sum
            (e8Submodule_le_affineE8Submodule (list_sum_mem_e8Submodule (α :: rs) hroots)) *
          muTVec pre₀ := by
  intro pre₀
  have hrs : ∀ β ∈ rs, β ∈ e8RootPlus ∪ e8RootMinus :=
    fun β hβ ↦ hroots β (List.mem_cons_of_mem α hβ)
  have hconj :
      muTVec pre₀ * stackWalls (concatRootBlockWalls (α :: rs) hroots) * muTVec pre₀ =
        stackWalls (alternatingWalls (concatRootBlockBitVectors (α :: rs) hroots)) := by
    rw [stackWalls_concatRootBlockWalls_eq_triple]
    change muTVec pre₀ *
        stackTripleWalls (rootBlockTriple α _ :: rootTripleList rs hrs) * muTVec pre₀ =
      stackWalls (alternatingWalls (mergeRootTriples pre₀
        (rootBlockTriple α _ :: rootTripleList rs hrs)))
    exact (stackWalls_alternatingWalls_mergeRootTriples pre₀ _ _).symm
  refine ⟨hconj, ?_⟩
  have hpinv : (muTVec pre₀)⁻¹ = muTVec pre₀ := inv_eq_of_mul_eq_one_right (muTVec_mul_self pre₀)
  rw [← hconj, mul_inv_rev, mul_inv_rev, hpinv, stackWalls_concatRootBlockWalls_inv]
  simp only [mul_assoc]

private theorem affineRootPlusOfVec_zero_eq : affineRootPlusOfVec 0 = e8SimpleRoot 0 := by
  rw [affineRootPlusOfVec_apply, e8SimpleRoot_zero]
  have hhw : bitHalfWeight (0 : evenBitVectors) = 0 := by decide
  simp [hhw, sub_eq_add_neg]

theorem e8SimpleRoot_zero_mem_e8RootPlus : e8SimpleRoot 0 ∈ e8RootPlus := by
  rw [← affineRootPlusOfVec_zero_eq, affineRootPlusOfVec_mem_e8RootPlus_iff]
  rfl

/-- Concrete check for $\mathcal{F} = 4\alpha_1$ ($N(\mathcal{F}) = (-2^8)$): for
`roots = [e8SimpleRoot 0, e8SimpleRoot 0]`, cyclic mod-2 merging produces four copies of
`prefixBitVector 4 = (1^8)` (length $4$, matching Fig. 21). -/
theorem concatRootBlockBitVectors_four_alpha1
    (hroots : ∀ α ∈ ([e8SimpleRoot 0, e8SimpleRoot 0] : List dp9Lattice),
      α ∈ e8RootPlus ∪ e8RootMinus) :
    weightMap (2 • ([e8SimpleRoot 0, e8SimpleRoot 0] : List dp9Lattice).sum) = (fun _ ↦ -2) ∧
      concatRootBlockBitVectors [e8SimpleRoot 0, e8SimpleRoot 0] hroots =
        [prefixBitVector 4, prefixBitVector 4, prefixBitVector 4, prefixBitVector 4] ∧
      (concatRootBlockBitVectors [e8SimpleRoot 0, e8SimpleRoot 0] hroots).length = 4 := by
  have h0_mem : e8SimpleRoot 0 ∈ affineRootPlus := by
    have h := e8SimpleRoot_zero_mem_e8RootPlus
    rw [mem_e8RootPlus_iff] at h
    exact (mem_affineRootPlus_iff _).mpr ⟨e8Submodule_le_affineE8Submodule h.1, h.2.1, h.2.2⟩
  have hF0 : dp9Lattice.integralForm (e8SimpleRoot 0) rulingFiber = 1 :=
    (mem_affineRootPlus_iff _).mp h0_mem |>.2.2
  have hv0 : affineRootPlusEquiv.symm ⟨e8SimpleRoot 0, h0_mem⟩ = 0 := by
    rw [Equiv.symm_apply_eq]
    ext1
    change e8SimpleRoot 0 = (affineRootPlusEquiv 0).1
    rw [coe_affineRootPlusEquiv]
    exact affineRootPlusOfVec_zero_eq.symm
  have htriple :
      rootBlockTriple (e8SimpleRoot 0) (hroots (e8SimpleRoot 0) (List.mem_cons_self ..)) =
        (prefixBitVector 4, prefixBitVector 4, 0) := by
    simp only [rootBlockTriple, hF0, ↓reduceDIte]
    have hv' : affineRootPlusEquiv.symm ⟨e8SimpleRoot 0, _⟩ = 0 := hv0
    rw [hv', add_zero]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [List.sum_cons, List.sum_nil, add_zero, map_nsmul, map_add, Pi.smul_apply,
      Pi.add_apply, weightMap_e8SimpleRoot_zero, basicFluxTubeWeight_apply, nsmul_eq_mul]
    norm_num
  · simp only [concatRootBlockBitVectors, rootTripleList, htriple, mergeRootTriples, zero_add]
  · simp only [concatRootBlockBitVectors, rootTripleList, htriple, mergeRootTriples,
      List.length_cons, List.length_nil]

private theorem exists_root_list_of_mem_e8Submodule {γ : dp9Lattice} (hγ : γ ∈ e8Submodule) :
    ∃ roots : List dp9Lattice,
      (∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus) ∧ roots.sum = γ := by
  have hneg_closed : ∀ r : dp9Lattice,
      r ∈ e8RootPlus ∪ e8RootMinus → -r ∈ e8RootPlus ∪ e8RootMinus := by
    rintro r (hp | hm)
    · obtain ⟨hE8, hn, hF⟩ := (mem_e8RootPlus_iff r).mp hp
      exact Or.inr ((mem_e8RootMinus_iff (-r)).mpr
        ⟨e8Submodule.neg_mem hE8, by simpa using hn, by simp [hF]⟩)
    · obtain ⟨hE8, hn, hF⟩ := (mem_e8RootMinus_iff r).mp hm
      exact Or.inl ((mem_e8RootPlus_iff (-r)).mpr
        ⟨e8Submodule.neg_mem hE8, by simpa using hn, by simp [hF]⟩)
  have hnsmul : ∀ (n : ℕ) (l : List dp9Lattice),
      (∀ α ∈ l, α ∈ e8RootPlus ∪ e8RootMinus) →
      ∃ l' : List dp9Lattice,
        (∀ α ∈ l', α ∈ e8RootPlus ∪ e8RootMinus) ∧ l'.sum = n • l.sum := fun n l hl ↦ by
    induction n with
    | zero => exact ⟨[], by simp, by simp⟩
    | succ n ih =>
      obtain ⟨l', hl', hsum⟩ := ih
      refine ⟨l ++ l', fun α hα ↦ ?_, by rw [List.sum_append, hsum, succ_nsmul, add_comm]⟩
      rcases List.mem_append.mp hα with h1 | h2
      · exact hl α h1
      · exact hl' α h2
  rw [← span_e8RootSet_eq_e8Submodule] at hγ
  induction hγ using Submodule.span_induction with
  | mem r hr => exact ⟨[r], fun α hα ↦ (List.mem_singleton.mp hα) ▸ hr, by simp⟩
  | zero => exact ⟨[], by simp, by simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨lx, hlx, hsx⟩ := ihx; obtain ⟨ly, hly, hsy⟩ := ihy
    refine ⟨lx ++ ly, fun α hα ↦ ?_, by rw [List.sum_append, hsx, hsy]⟩
    rcases List.mem_append.mp hα with h1 | h2
    · exact hlx α h1
    · exact hly α h2
  | smul z x _ ihx =>
    obtain ⟨lx, hlx, hsx⟩ := ihx
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · obtain ⟨l', hl', hsum⟩ := hnsmul n lx hlx
      exact ⟨l', hl', by simpa [hsx] using hsum⟩
    · let lneg := lx.map Neg.neg
      have hlneg : ∀ α ∈ lneg, α ∈ e8RootPlus ∪ e8RootMinus := fun α hα ↦ by
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα; exact hneg_closed β (hlx β hβ)
      have hsum_neg : lneg.sum = -lx.sum := by
        clear hlx hsx hlneg
        induction lx with
        | nil => simp [lneg]
        | cons a as ihl => simp only [lneg, List.map_cons, List.sum_cons] at ihl ⊢; rw [ihl]; abel
      obtain ⟨l', hl', hsum⟩ := hnsmul n lneg hlneg
      refine ⟨l', hl', ?_⟩; rw [hsum, hsum_neg, hsx, neg_zsmul, natCast_zsmul, smul_neg]

/-- The 5-step geometric and quiver construction recipe for any non-zero non-center field-theory
flux $f \in \mathbb{Q}^8$ ($f \neq 0$, $\frac{1}{2} f \in E_8$). -/
theorem flux_torus_five_step_recipe (f : Fin 8 → ℚ)
    (hf_half : (fun i ↦ f i / 2) ∈ fieldTheoryE8Lattice) (hf_ne : f ≠ 0) :
    ∃! γ : dp9Lattice,
      ∃ hγ : γ ∈ e8Submodule,
        weightMap (2 • γ) = f ∧
        γ ≠ 0 ∧
        (∀ F : dp9Lattice, F ∈ e8Submodule → weightMap F = f → F = 2 • γ) ∧
        (∃ (roots : List dp9Lattice) (hroots : ∀ α ∈ roots, α ∈ e8RootPlus ∪ e8RootMinus),
          roots ≠ [] ∧
          roots.sum = γ ∧
          (stackWalls (concatRootBlockWalls roots hroots))⁻¹ =
            fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ) ∧
          (concatRootBlockBitVectors roots hroots).length = 2 * roots.length ∧
          1 ≤ (concatRootBlockBitVectors roots hroots).length ∧
          (∃ pre₀ : evenBitVectors,
            muTVec pre₀ * stackWalls (concatRootBlockWalls roots hroots) * muTVec pre₀ =
              stackWalls (alternatingWalls (concatRootBlockBitVectors roots hroots)) ∧
            (stackWalls (alternatingWalls (concatRootBlockBitVectors roots hroots)))⁻¹ =
              muTVec pre₀ *
                fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ) * muTVec pre₀) ∧
          ∀ g : Fin (concatRootBlockBitVectors roots hroots).length,
            Even (su2ChiralDoubletCount
              (generalFluxTorusQuiver _ (concatRootBlockBitVectors roots hroots).get f)
              (Sum.inl g))) ∧
        fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ) ≠ 1 ∧
        ¬ IsOfFinOrder (fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ)) ∧
        Function.Surjective
          (TauCeti.MappingTorus.proj
            (dp9RealHomeomorph
              (fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ)))) ∧
        ∀ δ : dp9Lattice, δ ∈ e8Submodule →
          (((fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ)).carrierEquiv δ = δ ↔
            dp9Lattice.integralForm (2 • γ) δ = 0) ∧
           ((fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ)).carrierEquiv δ = δ ↔
            ∑ i : Fin 8, f i * weightMap δ i = 0)) := by
  have himg : (fun i ↦ f i / 2) ∈ weightMap '' (e8Submodule : Set dp9Lattice) := by
    rw [weightMap_image_e8Submodule]; exact hf_half
  obtain ⟨γ, hγ, hNγ⟩ := himg
  have hN2γ : weightMap (2 • γ) = f := by
    ext i; have hi := congr_fun hNγ i
    simp only [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; linarith
  have hγ_ne : γ ≠ 0 := fun h0 ↦ hf_ne (by rw [← hN2γ, h0, smul_zero, map_zero])
  refine ⟨γ, ⟨hγ, hN2γ, hγ_ne, ?_, ?_, (fluxMonodromy_ne_one_of_ne_zero hγ hγ_ne).1,
    (fluxMonodromy_ne_one_of_ne_zero hγ hγ_ne).2, TauCeti.MappingTorus.proj_surjective _,
    ?_⟩, ?_⟩
  · exact fun F hF hNF ↦
      weightMap_injOn_e8Submodule hF (e8Submodule.nsmul_mem hγ 2) (hNF.trans hN2γ.symm)
  · obtain ⟨roots, hroots, hsum⟩ := exists_root_list_of_mem_e8Submodule hγ
    have hroots_ne : roots ≠ [] := by rintro rfl; exact hγ_ne hsum.symm
    have hlen_eq : (concatRootBlockBitVectors roots hroots).length = 2 * roots.length :=
      length_concatRootBlockBitVectors roots hroots
    have hlen_pos : 1 ≤ (concatRootBlockBitVectors roots hroots).length := by
      rw [hlen_eq]
      have hr_pos : 1 ≤ roots.length := List.length_pos_iff.mpr hroots_ne
      omega
    have halt : ∃ pre₀ : evenBitVectors,
        muTVec pre₀ * stackWalls (concatRootBlockWalls roots hroots) * muTVec pre₀ =
          stackWalls (alternatingWalls (concatRootBlockBitVectors roots hroots)) ∧
        (stackWalls (alternatingWalls (concatRootBlockBitVectors roots hroots)))⁻¹ =
          muTVec pre₀ *
            fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ) * muTVec pre₀ := by
      cases roots with
      | nil => exact absurd rfl hroots_ne
      | cons α rs =>
        obtain ⟨hc1, hc2⟩ := stackWalls_alternatingWalls_concatRootBlockBitVectors α rs hroots
        refine ⟨(rootBlockTriple α (hroots α (List.mem_cons_self ..))).1, hc1, ?_⟩
        subst hsum; exact hc2
    refine ⟨roots, hroots, hroots_ne, hsum, ?_, hlen_eq, hlen_pos, halt, fun g ↦
      (even_su2ChiralDoubletCount_generalFluxTorus hlen_pos
        (concatRootBlockBitVectors roots hroots).get f g).2⟩
    subst hsum; exact stackWalls_concatRootBlockWalls_inv roots hroots
  · intro δ hδ
    obtain ⟨_, h1, h2⟩ := fluxMonodromy_apply_and_fixed_iff hγ hδ
    rw [hN2γ] at h2; exact ⟨h1, h2⟩
  · rintro γ' ⟨hγ', hN2γ', _⟩
    apply weightMap_injOn_e8Submodule hγ' hγ; ext i
    have h1 := congr_fun hN2γ' i; have h2 := congr_fun hN2γ i
    simp only [map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h1 h2; linarith

/-- Unconditional non-degenerate witness for `flux_torus_five_step_recipe` (with flux
$f = (-2^8)$) and `muSWallTrajectory_properties` (with $\varepsilon = 1, m_{\mathrm{KK}} = 4,
\sigma_0 = 1$). -/
theorem flux_torus_five_step_recipe_witness :
    let f : Fin 8 → ℚ := fun _ ↦ -2
    (fun i ↦ f i / 2) ∈ fieldTheoryE8Lattice ∧ f ≠ 0 ∧
      (∃ γ : dp9Lattice, ∃ hγ : γ ∈ e8Submodule,
        weightMap (2 • γ) = f ∧
        fluxMonodromy γ (e8Submodule_le_affineE8Submodule hγ) ≠ 1) ∧
      curveVolume (muSWallTrajectory 1 4 1 (1 / 2)) rulingSection = 0 := by
  intro f
  have hf_half : (fun i ↦ f i / 2) ∈ fieldTheoryE8Lattice := by
    rw [mem_fieldTheoryE8Lattice_iff, mem_so16WeightLattice_iff]
    refine ⟨Or.inl fun _ ↦ ⟨-1, by norm_num [f]⟩, -4, ?_⟩
    simp only [f, Fin.sum_univ_eight]; norm_num
  have hf_ne : f ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [f] at h0
  obtain ⟨γ, ⟨hγ, hN2γ, _, _, _, hne1, _⟩, _⟩ :=
    flux_torus_five_step_recipe f hf_half hf_ne
  have htraj := (muSWallTrajectory_properties 1 4 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.1
  exact ⟨hf_half, hf_ne, ⟨γ, hγ, hN2γ, hne1⟩, htraj⟩

end Papers.arxiv_2608_21238
