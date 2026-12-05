module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Nonisomorphic Graphs Can
   Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards", arXiv:2608.11930,
   https://arxiv.org/abs/2608.11930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11930.Blowup
public import Papers.arxiv_2608_11930.Selector
public import PaperLib.Combinatorics.SimpleGraph.VertexDeck

import Mathlib.Data.Sym.Card
import Mathlib.Tactic.FinCases

/-!
# Alternative 6-Port Seed `C_5 ⊔ K_1` Selector and Blowup (`arXiv:2608.11930`)

Formalizes the compact alternative 6-port selector and port-blowup machinery using the seed
`C_5 ⊔ K_1` from Section 4 (`\label{sec:experiment}`, `\label{tab:checks}` row 4) of Sergey
Ivanov, *"Nonisomorphic Graphs Can Share an Arbitrarily Large Fraction of Their Vertex-Deleted
Cards"* (`arXiv:2608.11930`, `Common_Card_Overlap_Fixed_r_v4.tex`).

## Main declarations

* `Papers.arxiv_2608_11930.altSixSeed`, `Papers.arxiv_2608_11930.altSixSeedAut_even`,
  `Papers.arxiv_2608_11930.altSixSeedAut_card`, `Papers.arxiv_2608_11930.altSixOrbit`,
  `Papers.arxiv_2608_11930.altSixOrbit_card`,
  `Papers.arxiv_2608_11930.altSixNonportCount_val`:
  the seed `C_5 ⊔ K_1` on `Fin 6`, its automorphism group `D_5 ⊂ Even(6)` of order `10`, its
  even-permutation orbit of size `36`, and its `51` nonport vertices (`15 + 36`).
* `Papers.arxiv_2608_11930.altSixPairFreq`, `Papers.arxiv_2608_11930.altSixPairFreq_val`:
  uniform pair-vertex incidence multiplicity `12` across `altSixOrbit`.
* `Papers.arxiv_2608_11930.altSixSelGraph`, `Papers.arxiv_2608_11930.altSixSel_portPerm_iff`:
  the `57`-vertex alternative 6-port selector (`5 < 14 < 40` layer degrees) allowing precisely even
  port permutations.
* `Papers.arxiv_2608_11930.altSixBlowupGraph`,
  `Papers.arxiv_2608_11930.altSixBlowup_iso_iff`,
  `Papers.arxiv_2608_11930.altSixBlowupVertexCardPortIso`:
  port blowups, isomorphism characterization via even port permutations, and port-card reduction.

## Source correspondence

* Section 4 (`\label{sec:experiment}`, `\label{tab:checks}` row 4): seed, selector, and blowup
  constructions above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11930

/-! ### Seed `C_5 ⊔ K_1`, Symmetry Group `D_5`, and Even Orbit -/

section AltSixSeed

/-- Decidable adjacency boolean for the alternative 6-port seed `C_5 ⊔ K_1`. -/
def altSixSeedRel (x y : Fin 6) : Bool :=
  (x = 0 && (y = 1 || y = 4)) || (x = 1 && (y = 0 || y = 2)) ||
  (x = 2 && (y = 1 || y = 3)) || (x = 3 && (y = 2 || y = 4)) ||
  (x = 4 && (y = 3 || y = 0))

/-- Alternative 6-vertex seed graph `C_5 ⊔ K_1` on `Fin 6` (5-cycle `0-1-2-3-4-0` plus isolated
vertex `5`). -/
def altSixSeed : SimpleGraph (Fin 6) where
  Adj x y := altSixSeedRel x y = true
  symm := ⟨fun x y h ↦ by revert x y h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩

/-- Decidable adjacency instance for `altSixSeed`. -/
instance instDecidableRelAltSixSeedAdj : DecidableRel altSixSeed.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (altSixSeedRel x y = true))

/-- The isolated vertex `5` in `altSixSeed` has degree `0`. -/
theorem altSixSeed_degree_five : altSixSeed.degree 5 = 0 := by
  decide

/-- Every vertex `x ≠ 5` in the 5-cycle component of `altSixSeed` has degree `2`. -/
theorem altSixSeed_degree_lt_five {x : Fin 6} (hx : x ≠ 5) : altSixSeed.degree x = 2 := by
  revert x hx
  decide

/-- The alternative seed `C_5 ⊔ K_1` has `5` edges. -/
theorem altSixSeed_edge_card : altSixSeed.edgeFinset.card = 5 := by
  have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges altSixSeed
  have hsum : ∑ v : Fin 6, altSixSeed.degree v = 10 := by decide
  omega

/-- 5-cycle generator `(0 1 2 3 4)` on `Fin 6` fixing vertex `5`. -/
def c5Perm : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

/-- Reflection `(1 4)(2 3)` on `Fin 6` fixing vertices `0` and `5`. -/
def ref0Perm : Equiv.Perm (Fin 6) :=
  Equiv.swap 1 4 * Equiv.swap 2 3

private lemma sign_c5Perm : Equiv.Perm.sign c5Perm = 1 := by
  rw [c5Perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  decide

private lemma sign_ref0Perm : Equiv.Perm.sign ref0Perm = 1 := by
  rw [ref0Perm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide)]
  decide

private lemma permMap_c5Perm : permMap c5Perm altSixSeed = altSixSeed := by
  rw [permMap_eq_self_iff]
  decide

private lemma permMap_ref0Perm : permMap ref0Perm altSixSeed = altSixSeed := by
  rw [permMap_eq_self_iff]
  decide

private lemma permMap_c5Perm_pow (m : ℕ) :
    permMap (c5Perm ^ m) altSixSeed = altSixSeed := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', permMap_mul, ih, permMap_c5Perm]

/-- Dihedral group element `c5Perm ^ a * (if rev then ref0Perm else 1)` in `Aut(C_5 ⊔ K_1)`. -/
def d5Perm (a : Fin 5) (rev : Bool) : Equiv.Perm (Fin 6) :=
  c5Perm ^ a.1 * (if rev then ref0Perm else 1)

/-- Every `d5Perm a rev` stabilizes `altSixSeed` under `permMap`. -/
theorem permMap_d5Perm (a : Fin 5) (rev : Bool) :
    permMap (d5Perm a rev) altSixSeed = altSixSeed := by
  dsimp [d5Perm]
  rw [permMap_mul]
  cases rev
  · simp [permMap_c5Perm_pow]
  · simp [permMap_ref0Perm, permMap_c5Perm_pow]

private lemma sign_d5Perm (a : Fin 5) (rev : Bool) :
    Equiv.Perm.sign (d5Perm a rev) = 1 := by
  dsimp [d5Perm]
  rw [Equiv.Perm.sign_mul, map_pow, sign_c5Perm, one_pow]
  cases rev
  · simp
  · simp [sign_ref0Perm]

private lemma c5Perm_pow_zero (x : Fin 5) :
    (c5Perm ^ x.1) 0 = ⟨x.1, by omega⟩ := by
  fin_cases x <;> decide

private lemma c5Perm_pow_five (x : Fin 5) :
    (c5Perm ^ x.1) 5 = 5 := by
  fin_cases x <;> decide

private lemma d5Perm_injective : Function.Injective (fun p : Fin 5 × Bool ↦ d5Perm p.1 p.2) := by
  rintro ⟨a₁, rev₁⟩ ⟨a₂, rev₂⟩ h
  have h0 : d5Perm a₁ rev₁ 0 = d5Perm a₂ rev₂ 0 := DFunLike.congr_fun h 0
  have href0 : ref0Perm 0 = 0 := by decide
  have ha12 : a₁ = a₂ := by
    have h0' : (c5Perm ^ a₁.1) 0 = (c5Perm ^ a₂.1) 0 := by
      cases rev₁ <;> cases rev₂ <;> simpa [d5Perm, href0] using h0
    rw [c5Perm_pow_zero a₁, c5Perm_pow_zero a₂] at h0'
    exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) h0')
  subst ha12
  have h1 : d5Perm a₁ rev₁ 1 = d5Perm a₁ rev₂ 1 := DFunLike.congr_fun h 1
  dsimp [d5Perm] at h1
  have hmul : (if rev₁ then ref0Perm else 1) 1 = (if rev₂ then ref0Perm else 1) 1 :=
    (c5Perm ^ a₁.1).injective h1
  cases rev₁ <;> cases rev₂
  · rfl
  · exfalso; exact (by decide : (1 : Fin 6) ≠ ref0Perm 1) hmul
  · exfalso; exact (by decide : ref0Perm 1 ≠ 1) hmul
  · rfl

private lemma altSix_adj_zero {x : Fin 6} (hx : altSixSeed.Adj 0 x) :
    x = 1 ∨ x = 4 := by
  revert x hx; decide

private lemma altSix_adj_one {x : Fin 6} (hx : altSixSeed.Adj 1 x) (hne : x ≠ 0) :
    x = 2 := by
  revert x hx hne; decide

private lemma altSix_adj_two_ne_one {x : Fin 6} (hx : altSixSeed.Adj 2 x) (hne : x ≠ 1) :
    x = 3 := by
  revert x hx hne; decide

private lemma altSix_adj_three_ne_two {x : Fin 6} (hx : altSixSeed.Adj 3 x) (hne : x ≠ 2) :
    x = 4 := by
  revert x hx hne; decide

private lemma altSix_adj_four {x : Fin 6} (hx : altSixSeed.Adj 4 x) (hne : x ≠ 0) :
    x = 3 := by
  revert x hx hne; decide

private lemma altSix_adj_three_ne_four {x : Fin 6} (hx : altSixSeed.Adj 3 x) (hne : x ≠ 4) :
    x = 2 := by
  revert x hx hne; decide

private lemma altSix_adj_two_ne_three {x : Fin 6} (hx : altSixSeed.Adj 2 x) (hne : x ≠ 3) :
    x = 1 := by
  revert x hx hne; decide

private lemma altSixSeedAut_eq_d5Perm (φ : altSixSeed ≃g altSixSeed) :
    ∃ a : Fin 5, ∃ rev : Bool, φ.toEquiv = d5Perm a rev := by
  have h5 : φ 5 = 5 := by
    by_contra hne
    have hdeg := φ.degree_eq 5
    rw [altSixSeed_degree_five, altSixSeed_degree_lt_five hne] at hdeg
    omega
  have h0ne5 : φ 0 ≠ 5 := fun h ↦ by
    have := φ.injective (h.trans h5.symm)
    cases this
  let a : Fin 5 := ⟨(φ 0).1, by
    have hlt : (φ 0).1 < 6 := (φ 0).isLt
    have hne : (φ 0).1 ≠ 5 := fun h ↦ h0ne5 (Fin.ext h)
    omega⟩
  have hca : (c5Perm ^ a.1) 0 = φ 0 := by
    rw [c5Perm_pow_zero a]
  let ψ : Equiv.Perm (Fin 6) := (c5Perm ^ a.1)⁻¹ * φ.toEquiv
  have hc_inv : permMap (c5Perm ^ a.1)⁻¹ altSixSeed = altSixSeed := by
    nth_rw 1 [← permMap_c5Perm_pow a.1]
    exact permMap_inv_cancel_left _ _
  have hstab : permMap ψ altSixSeed = altSixSeed := by
    rw [permMap_mul, permMap_toEquiv_iso, hc_inv]
  have hadj_pres : ∀ x y : Fin 6, altSixSeed.Adj (ψ x) (ψ y) ↔ altSixSeed.Adj x y :=
    (permMap_eq_self_iff ψ altSixSeed).mp hstab
  have hψ0 : ψ 0 = 0 := by
    change (c5Perm ^ a.1).symm (φ 0) = 0
    rw [← hca]
    exact Equiv.symm_apply_apply _ _
  have hψ5 : ψ 5 = 5 := by
    have h5' : φ 5 = (c5Perm ^ a.1) 5 := h5.trans (c5Perm_pow_five a).symm
    change (c5Perm ^ a.1).symm (φ 5) = 5
    rw [h5']
    exact Equiv.symm_apply_apply _ _
  have h01 : altSixSeed.Adj 0 (ψ 1) := by
    rw [← hψ0]
    exact (hadj_pres 0 1).mpr (by decide)
  rcases altSix_adj_zero h01 with hψ1 | hψ1
  · have hψ2 : ψ 2 = 2 := by
      have hadj : altSixSeed.Adj (ψ 1) (ψ 2) := (hadj_pres 1 2).mpr (by decide)
      rw [hψ1] at hadj
      have hne : ψ 2 ≠ 0 := fun h ↦ by
        have := ψ.injective (h.trans hψ0.symm); cases this
      exact altSix_adj_one hadj hne
    have hψ3 : ψ 3 = 3 := by
      have hadj : altSixSeed.Adj (ψ 2) (ψ 3) := (hadj_pres 2 3).mpr (by decide)
      rw [hψ2] at hadj
      have hne : ψ 3 ≠ 1 := fun h ↦ by
        have := ψ.injective (h.trans hψ1.symm); cases this
      exact altSix_adj_two_ne_one hadj hne
    have hψ4 : ψ 4 = 4 := by
      have hadj : altSixSeed.Adj (ψ 3) (ψ 4) := (hadj_pres 3 4).mpr (by decide)
      rw [hψ3] at hadj
      have hne : ψ 4 ≠ 2 := fun h ↦ by
        have := ψ.injective (h.trans hψ2.symm); cases this
      exact altSix_adj_three_ne_two hadj hne
    have hψ_id : ψ = 1 := by
      ext x
      fin_cases x <;> simp [hψ0, hψ1, hψ2, hψ3, hψ4, hψ5]
    refine ⟨a, false, ?_⟩
    calc φ.toEquiv = (c5Perm ^ a.1) * ψ := by simp [ψ]
      _ = d5Perm a false := by simp [d5Perm, hψ_id]
  · have hψ2 : ψ 2 = 3 := by
      have hadj : altSixSeed.Adj (ψ 1) (ψ 2) := (hadj_pres 1 2).mpr (by decide)
      rw [hψ1] at hadj
      have hne : ψ 2 ≠ 0 := fun h ↦ by
        have := ψ.injective (h.trans hψ0.symm); cases this
      exact altSix_adj_four hadj hne
    have hψ3 : ψ 3 = 2 := by
      have hadj : altSixSeed.Adj (ψ 2) (ψ 3) := (hadj_pres 2 3).mpr (by decide)
      rw [hψ2] at hadj
      have hne : ψ 3 ≠ 4 := fun h ↦ by
        have := ψ.injective (h.trans hψ1.symm); cases this
      exact altSix_adj_three_ne_four hadj hne
    have hψ4 : ψ 4 = 1 := by
      have hadj : altSixSeed.Adj (ψ 3) (ψ 4) := (hadj_pres 3 4).mpr (by decide)
      rw [hψ3] at hadj
      have hne : ψ 4 ≠ 3 := fun h ↦ by
        have := ψ.injective (h.trans hψ2.symm); cases this
      exact altSix_adj_two_ne_three hadj hne
    have hψ_ref : ψ = ref0Perm := by
      ext x
      fin_cases x <;>
        simp [hψ0, hψ1, hψ2, hψ3, hψ4, hψ5, ref0Perm, Equiv.swap_apply_def]
    refine ⟨a, true, ?_⟩
    calc φ.toEquiv = (c5Perm ^ a.1) * ψ := by simp [ψ]
      _ = d5Perm a true := by simp [d5Perm, hψ_ref]

/-- Every automorphism of the alternative 6-port seed `C_5 ⊔ K_1` is an even permutation. -/
theorem altSixSeedAut_even (φ : altSixSeed ≃g altSixSeed) :
    Equiv.Perm.sign φ.toEquiv = 1 := by
  obtain ⟨a, rev, hφ⟩ := altSixSeedAut_eq_d5Perm φ
  rw [hφ, sign_d5Perm]

/-- Equivalence between `Fin 5 × Bool` and `altSixSeed ≃g altSixSeed` (`D_5` symmetry group). -/
noncomputable def altSixSeedAutEquiv :
    Fin 5 × Bool ≃ (altSixSeed ≃g altSixSeed) := by
  classical
  let toFun : Fin 5 × Bool → (altSixSeed ≃g altSixSeed) := fun p ↦
    isoOfPermMapEq (permMap_d5Perm p.1 p.2)
  have hsurj : Function.Surjective toFun := fun φ ↦ by
    obtain ⟨a, rev, hφ⟩ := altSixSeedAut_eq_d5Perm φ
    refine ⟨(a, rev), RelIso.ext fun x ↦ ?_⟩
    exact DFunLike.congr_fun hφ.symm x
  have hinj : Function.Injective toFun := fun p₁ p₂ h ↦ by
    apply d5Perm_injective
    ext x
    exact congrArg Fin.val (DFunLike.congr_fun h x)
  exact Equiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- The alternative 6-port seed `C_5 ⊔ K_1` has exactly `10` automorphisms (`|D_5| = 10`). -/
theorem altSixSeedAut_card : Nat.card (altSixSeed ≃g altSixSeed) = 10 := by
  rw [← Nat.card_congr altSixSeedAutEquiv, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- Even-permutation orbit of `altSixSeed` on `Fin 6`. -/
noncomputable def altSixOrbit : Finset (SimpleGraph (Fin 6)) := by
  classical
  exact (Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) ↦ Equiv.Perm.sign σ = 1)).image
    (fun σ ↦ permMap σ altSixSeed)

@[simp]
theorem mem_altSixOrbit {F : SimpleGraph (Fin 6)} :
    F ∈ altSixOrbit ↔
      ∃ σ : Equiv.Perm (Fin 6), Equiv.Perm.sign σ = 1 ∧ permMap σ altSixSeed = F := by
  classical
  simp [altSixOrbit]

/-- The alternative seed `altSixSeed` belongs to `altSixOrbit`. -/
theorem altSixSeed_mem_altSixOrbit : altSixSeed ∈ altSixOrbit :=
  mem_altSixOrbit.mpr ⟨1, Equiv.Perm.sign_one, permMap_one _⟩

/-- Every graph in `altSixOrbit` is isomorphic to `altSixSeed`. -/
theorem altSixOrbit_iso_seed {F : SimpleGraph (Fin 6)} (hF : F ∈ altSixOrbit) :
    Nonempty (altSixSeed ≃g F) := by
  obtain ⟨σ, _, rfl⟩ := mem_altSixOrbit.mp hF
  exact ⟨permMapIso σ altSixSeed⟩

/-- Every graph in `altSixOrbit` has `5` edges. -/
theorem card_edgeFinset_mem_altSixOrbit {F : SimpleGraph (Fin 6)} [Fintype F.edgeSet]
    (hF : F ∈ altSixOrbit) : F.edgeFinset.card = 5 := by
  obtain ⟨φ⟩ := altSixOrbit_iso_seed hF
  rw [← altSixSeed_edge_card]
  exact (SimpleGraph.Iso.card_edgeFinset_eq φ).symm

/-- Every even permutation of `Fin 6` preserves `altSixOrbit`. -/
theorem permMap_mem_altSixOrbit_of_even {τ : Equiv.Perm (Fin 6)} (hτ : Equiv.Perm.sign τ = 1)
    {F : SimpleGraph (Fin 6)} (hF : F ∈ altSixOrbit) : permMap τ F ∈ altSixOrbit := by
  obtain ⟨σ, hσ, rfl⟩ := mem_altSixOrbit.mp hF
  exact mem_altSixOrbit.mpr ⟨τ * σ, by simp [hτ, hσ], permMap_mul τ σ altSixSeed⟩

/-- A permutation of `Fin 6` preserves `altSixOrbit` iff it is even. -/
theorem permMap_mem_altSixOrbit_iff (τ : Equiv.Perm (Fin 6)) :
    (∀ F ∈ altSixOrbit, permMap τ F ∈ altSixOrbit) ↔ Equiv.Perm.sign τ = 1 := by
  constructor
  · intro hpres
    obtain ⟨α, hα, hEq⟩ := mem_altSixOrbit.mp (hpres altSixSeed altSixSeed_mem_altSixOrbit)
    have hstab : permMap (α⁻¹ * τ) altSixSeed = altSixSeed := by
      rw [permMap_mul, ← hEq, permMap_inv_cancel_left]
    have hsign : Equiv.Perm.sign (α⁻¹ * τ) = 1 := altSixSeedAut_even (isoOfPermMapEq hstab)
    simpa [hα] using hsign
  · intro hτ F hF
    exact permMap_mem_altSixOrbit_of_even hτ hF

/-- The even-permutation orbit of `C_5 ⊔ K_1` has size `|A_6| / |D_5| = 360 / 10 = 36`. -/
theorem altSixOrbit_card : altSixOrbit.card = 36 := by
  classical
  let f : evenPerms (Fin 6) → SimpleGraph (Fin 6) := fun σ ↦ permMap σ.1 altSixSeed
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (evenPerms (Fin 6))), f σ ∈ altSixOrbit :=
    fun σ _ ↦ mem_altSixOrbit.mpr ⟨σ.1, mem_evenPerms.mp σ.2, rfl⟩
  let stab : Type := {σ : evenPerms (Fin 6) // permMap σ.1 altSixSeed = altSixSeed}
  have hstab_card : Fintype.card stab = 10 := by
    have e : stab ≃ (altSixSeed ≃g altSixSeed) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ isoOfPermMapEq hσ
        invFun := fun φ ↦
          ⟨⟨φ.toEquiv, mem_evenPerms.mpr (altSixSeedAut_even φ)⟩, permMap_toEquiv_iso φ⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_eq_nat_card, Nat.card_congr e, altSixSeedAut_card]
  have hfib : ∀ F ∈ altSixOrbit,
      ({σ ∈ (Finset.univ : Finset (evenPerms (Fin 6))) | f σ = F} : Finset _).card = 10 := by
    intro F hF
    obtain ⟨α, hα, rfl⟩ := mem_altSixOrbit.mp hF
    let αe : evenPerms (Fin 6) := ⟨α, mem_evenPerms.mp hα⟩
    rw [← hstab_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨αe⁻¹ * σ, ?_⟩
        invFun := fun ⟨τ, hτ⟩ ↦ ⟨αe * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨τ, _⟩ ↦ Subtype.ext (by simp) }
    · have hf : permMap σ.1 altSixSeed = permMap α altSixSeed := (Finset.mem_filter.mp hσ).2
      change permMap (α⁻¹ * σ.1) altSixSeed = altSixSeed
      rw [permMap_mul, hf, permMap_inv_cancel_left]
    · change permMap (α * τ.1) altSixSeed = permMap α altSixSeed
      rw [permMap_mul, hτ]
  have hsum : Fintype.card (evenPerms (Fin 6)) = altSixOrbit.card * 10 := by
    calc Fintype.card (evenPerms (Fin 6))
        = (Finset.univ : Finset (evenPerms (Fin 6))).card := (Finset.card_univ).symm
      _ = ∑ F ∈ altSixOrbit,
            ({σ ∈ (Finset.univ : Finset (evenPerms (Fin 6))) | f σ = F}).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ _F ∈ altSixOrbit, 10 := Finset.sum_congr rfl hfib
      _ = altSixOrbit.card * 10 := by simp [Finset.sum_const, smul_eq_mul]
  have hEven := two_mul_card_evenPerms (Fin 6)
  rw [Fintype.card_fin, hsum] at hEven
  norm_num [Nat.factorial] at hEven
  omega

/-- Nonport vertex count `C'_6 = (6 choose 2) + |altSixOrbit|` for the alternative 6-port
selector. -/
noncomputable def altSixNonportCount : ℕ :=
  (6 : ℕ).choose 2 + altSixOrbit.card

/-- Exact nonport vertex count `C'_6 = 15 + 36 = 51` for the alternative 6-port selector. -/
theorem altSixNonportCount_val : altSixNonportCount = 51 := by
  rw [altSixNonportCount, altSixOrbit_card]
  decide

end AltSixSeed

/-! ### Pair-Vertex Incidence Multiplicity `λ' = 12` -/

section AltSixPairMult

/-- Number of graphs in `altSixOrbit` containing the unordered pair `q : PairVert 6`. -/
noncomputable def altSixPairFreq (q : PairVert 6) : ℕ := by
  classical
  exact (altSixOrbit.filter (fun F ↦ q.1 ∈ F.edgeSet)).card

/-- `altSixPairFreq` is independent of the choice of pair `q : PairVert 6`. -/
theorem altSixPairFreq_eq (q₁ q₂ : PairVert 6) :
    altSixPairFreq q₁ = altSixPairFreq q₂ := by
  classical
  obtain ⟨σ, hσ, hq⟩ := exists_evenPerm_pairPair (k := 3) (by omega) q₁ q₂
  refine Finset.card_bij (fun F _ ↦ permMap σ F) ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨permMap_mem_altSixOrbit_of_even hσ hF.1, ?_⟩
    rw [← hq]
    exact (mem_edgeSet_permMap_pairVert σ F q₁).mpr hF.2
  · intro F₁ _ F₂ _ h
    exact permMap_injective σ h
  · intro F' hF'
    rw [Finset.mem_filter] at hF'
    refine ⟨permMap σ⁻¹ F', Finset.mem_filter.mpr ⟨?_, ?_⟩, permMap_inv_cancel_right σ F'⟩
    · exact permMap_mem_altSixOrbit_of_even (by simp [hσ]) hF'.1
    · have hmem := (mem_edgeSet_permMap_pairVert σ (permMap σ⁻¹ F') q₁).symm
      rw [permMap_inv_cancel_right, hq] at hmem
      exact hmem.mpr hF'.2

/-- Every unordered pair `q : PairVert 6` appears in exactly `12` graphs of `altSixOrbit`. -/
theorem altSixPairFreq_val (q : PairVert 6) : altSixPairFreq q = 12 := by
  classical
  have hchoose : Nat.choose 6 2 = 15 := by decide
  have hsum_q : ∑ q' : PairVert 6, altSixPairFreq q' = 15 * altSixPairFreq q := by
    calc ∑ q' : PairVert 6, altSixPairFreq q'
        = ∑ _q' : PairVert 6, altSixPairFreq q :=
          Finset.sum_congr rfl fun q' _ ↦ altSixPairFreq_eq q' q
      _ = Fintype.card (PairVert 6) * altSixPairFreq q := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = 15 * altSixPairFreq q := by
          rw [card_pairVert, hchoose]
  have hsum_swap :
      ∑ q' : PairVert 6, altSixPairFreq q' =
        ∑ F ∈ altSixOrbit, ∑ q' : PairVert 6, if q'.1 ∈ F.edgeSet then 1 else 0 := by
    simp_rw [altSixPairFreq, Finset.card_filter]
    exact Finset.sum_comm
  have hinner : ∀ F ∈ altSixOrbit,
      (∑ q' : PairVert 6, if q'.1 ∈ F.edgeSet then 1 else 0) = 5 := by
    intro F hF
    rw [← card_edgeFinset_mem_altSixOrbit hF, Finset.sum_boole, Nat.cast_id]
    refine Finset.card_bij (fun q' _ ↦ q'.1) ?_ ?_ ?_
    · intro q' hq'; rw [Finset.mem_filter] at hq'; exact SimpleGraph.mem_edgeFinset.mpr hq'.2
    · intro q₁ _ q₂ _ h; exact Subtype.ext h
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      exact ⟨⟨e, SimpleGraph.not_isDiag_of_mem_edgeSet F he⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have htotal : 15 * altSixPairFreq q = 36 * 5 := by
    rw [← hsum_q, hsum_swap, Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      altSixOrbit_card]
  omega

/-- Every unordered pair `q : PairVert 6` misses some graph `F ∈ altSixOrbit`. -/
theorem exists_altSixOrbit_notMem (q : PairVert 6) :
    ∃ F : altSixOrbit, q.1 ∉ F.1.edgeSet := by
  classical
  let S : Finset (SimpleGraph (Fin 6)) := altSixOrbit.filter (fun F ↦ q.1 ∈ F.edgeSet)
  have hS_lt : S.card < altSixOrbit.card := by
    rw [show S.card = altSixPairFreq q from rfl, altSixPairFreq_val q, altSixOrbit_card]
    omega
  have hne : (altSixOrbit \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp h
    have := Finset.card_le_card hsub
    omega
  obtain ⟨F, hF⟩ := hne
  rw [Finset.mem_sdiff] at hF
  refine ⟨⟨F, hF.1⟩, fun hmem ↦ hF.2 (Finset.mem_filter.mpr ⟨hF.1, hmem⟩)⟩

end AltSixPairMult

/-! ### Alternative 6-Port Selector Graph on `57` Vertices -/

section AltSixSelector

/-- Vertices of the alternative 6-port selector (`6` ports, `15` pair vertices, and `36` selector
vertices). -/
inductive AltSixSelVertex : Type
  | port (i : Fin 6)
  | pair (q : PairVert 6)
  | sel (F : altSixOrbit)

/-- Equivalence between `AltSixSelVertex` and `Fin 6 ⊕ PairVert 6 ⊕ altSixOrbit`. -/
def altSixSelVertexEquivSum :
    AltSixSelVertex ≃ Fin 6 ⊕ (PairVert 6 ⊕ altSixOrbit) where
  toFun
    | .port i => Sum.inl i
    | .pair q => Sum.inr (Sum.inl q)
    | .sel F => Sum.inr (Sum.inr F)
  invFun
    | Sum.inl i => .port i
    | Sum.inr (Sum.inl q) => .pair q
    | Sum.inr (Sum.inr F) => .sel F
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | q | F <;> rfl

/-- Fintype instance for `AltSixSelVertex`. -/
noncomputable instance instFintypeAltSixSelVertex : Fintype AltSixSelVertex :=
  Fintype.ofEquiv _ altSixSelVertexEquivSum.symm

/-- Classical decidable equality instance for `AltSixSelVertex`. -/
noncomputable instance instDecidableEqAltSixSelVertex : DecidableEq AltSixSelVertex :=
  Classical.decEq _

/-- Exact vertex count `57` for `AltSixSelVertex`. -/
theorem card_altSixSelVertex : Fintype.card AltSixSelVertex = 57 := by
  rw [Fintype.card_congr altSixSelVertexEquivSum, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_fin, card_pairVert, Fintype.card_coe, altSixOrbit_card]
  decide

/-- Adjacency predicate of the alternative 6-port selector graph. -/
def altSixSelAdj : AltSixSelVertex → AltSixSelVertex → Prop
  | .port i, .pair q => i ∈ q.1
  | .pair q, .port i => i ∈ q.1
  | .pair q, .sel F => q.1 ∈ F.1.edgeSet
  | .sel F, .pair q => q.1 ∈ F.1.edgeSet
  | .sel F₁, .sel F₂ => F₁ ≠ F₂
  | _, _ => False

/-- The alternative 6-port parity selector graph on `57` vertices using seed `C_5 ⊔ K_1`. -/
def altSixSelGraph : SimpleGraph AltSixSelVertex where
  Adj := altSixSelAdj
  symm := ⟨fun u v h ↦ by
    rcases u with i | q | F <;> rcases v with i' | q' | F' <;> simp_all [altSixSelAdj, ne_comm]⟩
  loopless := ⟨fun u h ↦ by rcases u with i | q | F <;> simp [altSixSelAdj] at h⟩

/-- Classical decidable adjacency instance for `altSixSelGraph`. -/
noncomputable instance instDecidableRelAltSixSelGraphAdj : DecidableRel altSixSelGraph.Adj :=
  Classical.decRel _

@[simp]
theorem altSixSelGraph_adj_port_port (i j : Fin 6) :
    altSixSelGraph.Adj (.port i) (.port j) ↔ False := Iff.rfl

@[simp]
theorem altSixSelGraph_adj_port_pair (i : Fin 6) (q : PairVert 6) :
    altSixSelGraph.Adj (.port i) (.pair q) ↔ i ∈ q.1 := Iff.rfl

@[simp]
theorem altSixSelGraph_adj_pair_port (q : PairVert 6) (i : Fin 6) :
    altSixSelGraph.Adj (.pair q) (.port i) ↔ i ∈ q.1 := Iff.rfl

@[simp]
theorem altSixSelGraph_adj_port_sel (i : Fin 6) (F : altSixOrbit) :
    altSixSelGraph.Adj (.port i) (.sel F) ↔ False := Iff.rfl

@[simp]
theorem altSixSelGraph_adj_sel_port (F : altSixOrbit) (i : Fin 6) :
    altSixSelGraph.Adj (.sel F) (.port i) ↔ False := Iff.rfl

@[simp]
theorem altSixSelGraph_adj_pair_pair (q₁ q₂ : PairVert 6) :
    altSixSelGraph.Adj (.pair q₁) (.pair q₂) ↔ False := Iff.rfl

@[simp]
theorem altSixSelGraph_adj_pair_sel (q : PairVert 6) (F : altSixOrbit) :
    altSixSelGraph.Adj (.pair q) (.sel F) ↔ q.1 ∈ F.1.edgeSet := Iff.rfl

@[simp]
theorem altSixSelGraph_adj_sel_pair (F : altSixOrbit) (q : PairVert 6) :
    altSixSelGraph.Adj (.sel F) (.pair q) ↔ q.1 ∈ F.1.edgeSet := Iff.rfl

@[simp]
theorem altSixSelGraph_adj_sel_sel (F₁ F₂ : altSixOrbit) :
    altSixSelGraph.Adj (.sel F₁) (.sel F₂) ↔ F₁ ≠ F₂ := Iff.rfl

/-- Every port vertex in `altSixSelGraph` has degree `5`. -/
theorem altSixSelGraph_degree_port (i : Fin 6) : altSixSelGraph.degree (.port i) = 5 := by
  classical
  let e : {j : Fin 6 // j ≠ i} ≃ altSixSelGraph.neighborSet (.port i) :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨.pair (pairMk hj.symm), by simp⟩
      invFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port _, hv => False.elim (by simp at hv)
        | .sel _, hv => False.elim (by simp at hv)
        | .pair q, hv =>
            ⟨Sym2.Mem.other ((altSixSelGraph_adj_port_pair i q).mp hv),
              Sym2.other_ne q.2 ((altSixSelGraph_adj_port_pair i q).mp hv)⟩
      left_inv := fun ⟨j, hj⟩ ↦ by
        apply Subtype.ext
        have hspec := Sym2.other_spec (by simp : i ∈ (pairMk hj.symm).1)
        simp only [pairMk_val, Sym2.eq_iff] at hspec
        rcases hspec with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · exact absurd h1.symm hj
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with j | q | F
        · exact False.elim (by simp at hv)
        · apply Subtype.ext
          have hv' := (altSixSelGraph_adj_port_pair i q).mp hv
          change AltSixSelVertex.pair (pairMk (Sym2.other_ne q.2 hv').symm) =
            AltSixSelVertex.pair q
          congr 1; exact Subtype.ext (Sym2.other_spec hv')
        · exact False.elim (by simp at hv) }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e]
  have hcomp := Fintype.card_subtype_compl (fun j : Fin 6 ↦ j = i)
  have huniq : Fintype.card {j : Fin 6 // j = i} = 1 := Fintype.card_unique
  have hsub : Fintype.card {j : Fin 6 // j ≠ i} = Fintype.card {j : Fin 6 // ¬ j = i} :=
    Fintype.card_congr (Equiv.refl _)
  rw [hsub, hcomp, huniq, Fintype.card_fin]

/-- Every pair vertex in `altSixSelGraph` has degree `14`. -/
theorem altSixSelGraph_degree_pair (q : PairVert 6) : altSixSelGraph.degree (.pair q) = 14 := by
  classical
  let e : ({i : Fin 6 // i ∈ q.1} ⊕ {F : altSixOrbit // q.1 ∈ F.1.edgeSet}) ≃
      altSixSelGraph.neighborSet (.pair q) :=
    { toFun := fun
        | Sum.inl ⟨i, hi⟩ => ⟨.port i, (altSixSelGraph_adj_pair_port q i).mpr hi⟩
        | Sum.inr ⟨F, hF⟩ => ⟨.sel F, (altSixSelGraph_adj_pair_sel q F).mpr hF⟩
      invFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port i, hv => Sum.inl ⟨i, (altSixSelGraph_adj_pair_port q i).mp hv⟩
        | .pair _, hv => False.elim (by simp at hv)
        | .sel F, hv => Sum.inr ⟨F, (altSixSelGraph_adj_pair_sel q F).mp hv⟩
      left_inv := fun x ↦ by rcases x with ⟨i, hi⟩ | ⟨F, hF⟩ <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with i | q' | F <;> [rfl; exact False.elim (by simp at hv); rfl] }
  have hport : Fintype.card {i : Fin 6 // i ∈ q.1} = 2 := by
    have hto : Fintype.card {i : Fin 6 // i ∈ q.1} = q.1.toFinset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Sym2.mem_toFinset.mpr hi⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨i, Sym2.mem_toFinset.mp hi⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hto, Sym2.card_toFinset_of_not_isDiag q.1 q.2]
  have hsel : Fintype.card {F : altSixOrbit // q.1 ∈ F.1.edgeSet} = 12 := by
    rw [← altSixPairFreq_val q, altSixPairFreq, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨F, hF⟩ ↦ ⟨F.1, Finset.mem_filter.mpr ⟨F.2, hF⟩⟩
        invFun := fun ⟨F, hF⟩ ↦ ⟨⟨F, (Finset.mem_filter.mp hF).1⟩, (Finset.mem_filter.mp hF).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_sum,
    hport, hsel]

/-- Every selector vertex in `altSixSelGraph` has degree `40`. -/
theorem altSixSelGraph_degree_sel (F : altSixOrbit) :
    altSixSelGraph.degree (.sel F) = 40 := by
  classical
  let e : ({F' : altSixOrbit // F' ≠ F} ⊕ F.1.edgeSet) ≃
      altSixSelGraph.neighborSet (.sel F) :=
    { toFun := fun
        | Sum.inl ⟨F', hF'⟩ => ⟨.sel F', (altSixSelGraph_adj_sel_sel F F').mpr hF'.symm⟩
        | Sum.inr ⟨e, he⟩ =>
            ⟨.pair ⟨e, SimpleGraph.not_isDiag_of_mem_edgeSet F.1 he⟩,
              (altSixSelGraph_adj_sel_pair F _).mpr he⟩
      invFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .port _, hv => False.elim (by simp at hv)
        | .pair q, hv => Sum.inr ⟨q.1, (altSixSelGraph_adj_sel_pair F q).mp hv⟩
        | .sel F', hv => Sum.inl ⟨F', ((altSixSelGraph_adj_sel_sel F F').mp hv).symm⟩
      left_inv := fun x ↦ by rcases x with ⟨F', hF'⟩ | ⟨e, he⟩ <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with i | q | F' <;> [exact False.elim (by simp at hv); rfl; rfl] }
  have hsel : Fintype.card {F' : altSixOrbit // F' ≠ F} = 35 := by
    have hcomp := Fintype.card_subtype_compl (fun F' : altSixOrbit ↦ F' = F)
    have huniq : Fintype.card {F' : altSixOrbit // F' = F} = 1 := Fintype.card_unique
    have hsub : Fintype.card {F' : altSixOrbit // F' ≠ F} =
        Fintype.card {F' : altSixOrbit // ¬ F' = F} := Fintype.card_congr (Equiv.refl _)
    rw [hsub, hcomp, huniq, Fintype.card_coe, altSixOrbit_card]
  have hedge : Fintype.card F.1.edgeSet = 5 := by
    rw [SimpleGraph.card_edgeSet, card_edgeFinset_mem_altSixOrbit F.2]
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_sum,
    hsel, hedge]

/-- Extension of an even port permutation `τ : Equiv.Perm (Fin 6)` to an automorphism of
`altSixSelGraph`. -/
noncomputable def altSixExtendIso (τ : Equiv.Perm (Fin 6)) (hτ : Equiv.Perm.sign τ = 1) :
    altSixSelGraph ≃g altSixSelGraph where
  toFun
    | .port i => .port (τ i)
    | .pair q => .pair (permPair τ q)
    | .sel F => .sel ⟨permMap τ F.1, permMap_mem_altSixOrbit_of_even hτ F.2⟩
  invFun
    | .port i => .port (τ.symm i)
    | .pair q => .pair (permPair τ.symm q)
    | .sel F => .sel ⟨permMap τ⁻¹ F.1, permMap_mem_altSixOrbit_of_even (by simp [hτ]) F.2⟩
  left_inv x := by rcases x with i | q | F <;> simp
  right_inv x := by rcases x with i | q | F <;> simp
  map_rel_iff' := by
    intro u v
    rcases u with i | q | F <;> rcases v with i' | q' | F' <;> simp

/-- Port permutations induced by automorphisms of `altSixSelGraph` are precisely even
permutations of `Fin 6`. -/
theorem altSixSel_portPerm_iff (τ : Equiv.Perm (Fin 6)) :
    (∃ φ : altSixSelGraph ≃g altSixSelGraph, ∀ i : Fin 6, φ (.port i) = .port (τ i)) ↔
      Equiv.Perm.sign τ = 1 := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hpair_map : ∀ q : PairVert 6, ∃ q' : PairVert 6, φ (.pair q) = .pair q' := fun q ↦ by
      have hd : altSixSelGraph.degree (φ (.pair q)) = 14 := by
        rw [φ.degree_eq, altSixSelGraph_degree_pair]
      rcases h : φ (.pair q) with i | q' | F
      · rw [h, altSixSelGraph_degree_port] at hd; omega
      · exact ⟨q', rfl⟩
      · rw [h, altSixSelGraph_degree_sel] at hd; omega
    let ψ : PairVert 6 → PairVert 6 := fun q ↦
      match φ (.pair q) with | .pair q' => q' | _ => q
    have hψ : ∀ q, φ (.pair q) = .pair (ψ q) := fun q ↦ by
      obtain ⟨q', hq'⟩ := hpair_map q; simp [ψ, hq']
    have hpair_eq : ∀ q, φ (.pair q) = .pair (permPair τ q) := fun q ↦ by
      rw [hψ q]
      congr 1
      refine eq_permPair_of_mem_iff τ ψ (fun i r ↦ ?_) q
      calc i ∈ r.1 ↔ altSixSelGraph.Adj (.port i) (.pair r) :=
            (altSixSelGraph_adj_port_pair i r).symm
        _ ↔ altSixSelGraph.Adj (φ (.port i)) (φ (.pair r)) := φ.map_rel_iff.symm
        _ ↔ altSixSelGraph.Adj (.port (τ i)) (.pair (ψ r)) := by rw [hφ i, hψ r]
        _ ↔ τ i ∈ (ψ r).1 := altSixSelGraph_adj_port_pair _ _
    have hsel_map : ∀ F : altSixOrbit, ∃ F' : altSixOrbit, φ (.sel F) = .sel F' := fun F ↦ by
      have hd : altSixSelGraph.degree (φ (.sel F)) = 40 := by
        rw [φ.degree_eq, altSixSelGraph_degree_sel]
      rcases h : φ (.sel F) with i | q | F'
      · rw [h, altSixSelGraph_degree_port] at hd; omega
      · rw [h, altSixSelGraph_degree_pair] at hd; omega
      · exact ⟨F', rfl⟩
    refine (permMap_mem_altSixOrbit_iff τ).mp fun F hF ↦ ?_
    obtain ⟨F', hF'⟩ := hsel_map ⟨F, hF⟩
    have hedge : ∀ q : PairVert 6, q.1 ∈ F.edgeSet ↔ q.1 ∈ (permMap τ⁻¹ F'.1).edgeSet := by
      intro q
      calc q.1 ∈ F.edgeSet
          ↔ altSixSelGraph.Adj (.pair q) (.sel ⟨F, hF⟩) :=
            (altSixSelGraph_adj_pair_sel q ⟨F, hF⟩).symm
        _ ↔ altSixSelGraph.Adj (φ (.pair q)) (φ (.sel ⟨F, hF⟩)) := φ.map_rel_iff.symm
        _ ↔ altSixSelGraph.Adj (.pair (permPair τ q)) (.sel F') := by
            rw [hpair_eq q, hF']
        _ ↔ (permPair τ q).1 ∈ F'.1.edgeSet := altSixSelGraph_adj_pair_sel _ _
        _ ↔ q.1 ∈ (permMap τ⁻¹ F'.1).edgeSet := by
            have h := mem_edgeSet_permMap_pairVert τ (permMap τ⁻¹ F'.1) q
            simpa [permMap_inv_cancel_right] using h
    have hgraph : permMap τ⁻¹ F'.1 = F := (simpleGraph_eq_of_pairVert_edgeSet_iff hedge).symm
    have hmap : permMap τ F = F'.1 := by rw [← hgraph, permMap_inv_cancel_right]
    rw [hmap]
    exact F'.2
  · intro hτ
    exact ⟨altSixExtendIso τ hτ, fun _ ↦ rfl⟩

end AltSixSelector

/-! ### Blowup of the Alternative 6-Port Selector -/

section AltSixBlowup

/-- Vertex type of the blowup `altSixBlowupGraph a` of `altSixSelGraph` by `a : Fin 6 → ℕ`. -/
inductive AltSixBlowupVertex (a : Fin 6 → ℕ) : Type
  | port (i : Fin 6) (u : Fin (a i))
  | pair (q : PairVert 6)
  | sel (F : altSixOrbit)

/-- Equivalence between `AltSixBlowupVertex a` and a nested sum over the three layers. -/
def altSixBlowupVertexEquivSum (a : Fin 6 → ℕ) :
    AltSixBlowupVertex a ≃ (Σ i : Fin 6, Fin (a i)) ⊕ (PairVert 6 ⊕ altSixOrbit) where
  toFun
    | .port i u => Sum.inl ⟨i, u⟩
    | .pair q => Sum.inr (Sum.inl q)
    | .sel F => Sum.inr (Sum.inr F)
  invFun
    | Sum.inl ⟨i, u⟩ => .port i u
    | Sum.inr (Sum.inl q) => .pair q
    | Sum.inr (Sum.inr F) => .sel F
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i, u⟩ | q | F <;> rfl

/-- Fintype instance for `AltSixBlowupVertex a`. -/
noncomputable instance instFintypeAltSixBlowupVertex (a : Fin 6 → ℕ) :
    Fintype (AltSixBlowupVertex a) :=
  Fintype.ofEquiv _ (altSixBlowupVertexEquivSum a).symm

/-- Classical decidable equality instance for `AltSixBlowupVertex a`. -/
noncomputable instance instDecidableEqAltSixBlowupVertex (a : Fin 6 → ℕ) :
    DecidableEq (AltSixBlowupVertex a) :=
  Classical.decEq _

/-- Exact vertex count of `AltSixBlowupVertex a`: `(∑ i, a i) + 51`. -/
theorem card_altSixBlowupVertex (a : Fin 6 → ℕ) :
    Fintype.card (AltSixBlowupVertex a) = (∑ i : Fin 6, a i) + 51 := by
  rw [Fintype.card_congr (altSixBlowupVertexEquivSum a), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sum, card_pairVert, Fintype.card_coe, altSixOrbit_card]
  simp only [Fintype.card_fin]
  have h15 : (6 : ℕ).choose 2 + 36 = 51 := by decide
  omega

/-- Contraction projection from `AltSixBlowupVertex a` to `AltSixSelVertex`. -/
def projToAltSixSel {a : Fin 6 → ℕ} : AltSixBlowupVertex a → AltSixSelVertex
  | .port i _ => .port i
  | .pair q => .pair q
  | .sel F => .sel F

@[simp]
theorem projToAltSixSel_port {a : Fin 6 → ℕ} (i : Fin 6) (u : Fin (a i)) :
    projToAltSixSel (.port i u : AltSixBlowupVertex a) = .port i := rfl

@[simp]
theorem projToAltSixSel_pair {a : Fin 6 → ℕ} (q : PairVert 6) :
    projToAltSixSel (.pair q : AltSixBlowupVertex a) = .pair q := rfl

@[simp]
theorem projToAltSixSel_sel {a : Fin 6 → ℕ} (F : altSixOrbit) :
    projToAltSixSel (.sel F : AltSixBlowupVertex a) = .sel F := rfl

/-- Port-class blowup graph of `altSixSelGraph` with class sizes `a : Fin 6 → ℕ`. -/
def altSixBlowupGraph (a : Fin 6 → ℕ) : SimpleGraph (AltSixBlowupVertex a) :=
  altSixSelGraph.comap projToAltSixSel

/-- Classical decidable adjacency instance for `altSixBlowupGraph a`. -/
noncomputable instance instDecidableRelAltSixBlowupGraphAdj (a : Fin 6 → ℕ) :
    DecidableRel (altSixBlowupGraph a).Adj :=
  SimpleGraph.instDecidableComapAdj _ _

@[simp]
theorem altSixBlowupGraph_adj_port_port (a : Fin 6 → ℕ) (i j : Fin 6)
    (u : Fin (a i)) (v : Fin (a j)) :
    (altSixBlowupGraph a).Adj (.port i u) (.port j v) ↔ False := Iff.rfl

@[simp]
theorem altSixBlowupGraph_adj_port_pair (a : Fin 6 → ℕ) (i : Fin 6)
    (u : Fin (a i)) (q : PairVert 6) :
    (altSixBlowupGraph a).Adj (.port i u) (.pair q) ↔ i ∈ q.1 := Iff.rfl

@[simp]
theorem altSixBlowupGraph_adj_pair_port (a : Fin 6 → ℕ) (q : PairVert 6)
    (i : Fin 6) (u : Fin (a i)) :
    (altSixBlowupGraph a).Adj (.pair q) (.port i u) ↔ i ∈ q.1 := Iff.rfl

@[simp]
theorem altSixBlowupGraph_adj_port_sel (a : Fin 6 → ℕ) (i : Fin 6)
    (u : Fin (a i)) (F : altSixOrbit) :
    (altSixBlowupGraph a).Adj (.port i u) (.sel F) ↔ False := Iff.rfl

@[simp]
theorem altSixBlowupGraph_adj_sel_port (a : Fin 6 → ℕ) (F : altSixOrbit)
    (i : Fin 6) (u : Fin (a i)) :
    (altSixBlowupGraph a).Adj (.sel F) (.port i u) ↔ False := Iff.rfl

@[simp]
theorem altSixBlowupGraph_adj_pair_pair (a : Fin 6 → ℕ) (q₁ q₂ : PairVert 6) :
    (altSixBlowupGraph a).Adj (.pair q₁) (.pair q₂) ↔ False := Iff.rfl

@[simp]
theorem altSixBlowupGraph_adj_pair_sel (a : Fin 6 → ℕ) (q : PairVert 6) (F : altSixOrbit) :
    (altSixBlowupGraph a).Adj (.pair q) (.sel F) ↔ q.1 ∈ F.1.edgeSet := Iff.rfl

@[simp]
theorem altSixBlowupGraph_adj_sel_pair (a : Fin 6 → ℕ) (F : altSixOrbit) (q : PairVert 6) :
    (altSixBlowupGraph a).Adj (.sel F) (.pair q) ↔ q.1 ∈ F.1.edgeSet := Iff.rfl

@[simp]
theorem altSixBlowupGraph_adj_sel_sel (a : Fin 6 → ℕ) (F₁ F₂ : altSixOrbit) :
    (altSixBlowupGraph a).Adj (.sel F₁) (.sel F₂) ↔ F₁ ≠ F₂ := Iff.rfl

/-- Port vertices in `AltSixBlowupVertex a` with equal port index and equal `Fin` value are
equal. -/
theorem altSixBlowupPort_eq_of_eq {a : Fin 6 → ℕ} {i₁ i₂ : Fin 6}
    {u₁ : Fin (a i₁)} {u₂ : Fin (a i₂)} (hi : i₁ = i₂) (hval : u₁.1 = u₂.1) :
    (AltSixBlowupVertex.port i₁ u₁ : AltSixBlowupVertex a) = .port i₂ u₂ := by
  subst hi; exact congrArg (AltSixBlowupVertex.port i₁) (Fin.ext hval)

/-- Equality of port vertices in `AltSixBlowupVertex a` implies equality of port indices and
`Fin` values. -/
theorem altSixBlowupPort_inj_val {a : Fin 6 → ℕ} {i₁ i₂ : Fin 6}
    {u₁ : Fin (a i₁)} {u₂ : Fin (a i₂)}
    (h : (AltSixBlowupVertex.port i₁ u₁ : AltSixBlowupVertex a) = .port i₂ u₂) :
    i₁ = i₂ ∧ u₁.1 = u₂.1 := by
  cases h; exact ⟨rfl, rfl⟩

/-- `altSixBlowupGraph a` is connected for arbitrary nonnegative class sizes `a : Fin 6 → ℕ`. -/
theorem altSixBlowupGraph_connected (a : Fin 6 → ℕ) : (altSixBlowupGraph a).Connected := by
  classical
  let s₀ : AltSixBlowupVertex a := .sel ⟨altSixSeed, altSixSeed_mem_altSixOrbit⟩
  have hsel : ∀ F : altSixOrbit, (altSixBlowupGraph a).Reachable (.sel F) s₀ := by
    intro F
    by_cases hF : F = ⟨altSixSeed, altSixSeed_mem_altSixOrbit⟩
    · subst hF; exact .rfl
    · exact SimpleGraph.Adj.reachable ((altSixBlowupGraph_adj_sel_sel a F _).mpr hF)
  have hpair : ∀ q : PairVert 6, (altSixBlowupGraph a).Reachable (.pair q) s₀ := by
    intro q
    have hpos : 0 < altSixPairFreq q := by rw [altSixPairFreq_val q]; omega
    obtain ⟨F, hF⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hF
    exact SimpleGraph.Adj.reachable
      ((altSixBlowupGraph_adj_pair_sel a q ⟨F, hF.1⟩).mpr hF.2) |>.trans (hsel ⟨F, hF.1⟩)
  have hto : ∀ v : AltSixBlowupVertex a, (altSixBlowupGraph a).Reachable v s₀ := by
    intro v
    rcases v with ⟨i, u⟩ | q | F
    · let j : Fin 6 := if i = 0 then 1 else 0
      have hij : j ≠ i := by fin_cases i <;> decide
      have hadj : (altSixBlowupGraph a).Adj (.port i u) (.pair (pairMk hij.symm)) := by simp
      exact hadj.reachable.trans (hpair (pairMk hij.symm))
    · exact hpair q
    · exact hsel F
  have : Nonempty (AltSixBlowupVertex a) := ⟨s₀⟩
  exact ⟨fun u v ↦ (hto u).trans (hto v).symm⟩

/-- Every port vertex in `altSixBlowupGraph a` has degree `5`. -/
theorem altSixBlowupGraph_degree_port (a : Fin 6 → ℕ) (i : Fin 6) (u : Fin (a i)) :
    (altSixBlowupGraph a).degree (.port i u) = 5 := by
  classical
  let e : (altSixBlowupGraph a).neighborSet (.port i u) ≃
      altSixSelGraph.neighborSet (.port i) :=
    { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .port _ _, hv => False.elim (by simp at hv)
        | .pair q, hv => ⟨.pair q, hv⟩
        | .sel _, hv => False.elim (by simp at hv)
      invFun := fun ⟨w, hw⟩ ↦ match w, hw with
        | .port _, hw => False.elim (by simp at hw)
        | .pair q, hw => ⟨.pair q, hw⟩
        | .sel _, hw => False.elim (by simp at hw)
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨_, _⟩ | q | F <;> [exact False.elim (by simp at hv); rfl;
          exact False.elim (by simp at hv)]
      right_inv := fun ⟨w, hw⟩ ↦ by
        rcases w with _ | q | F <;> [exact False.elim (by simp at hw); rfl;
          exact False.elim (by simp at hw)] }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
    SimpleGraph.card_neighborSet_eq_degree, altSixSelGraph_degree_port]

/-- Every pair vertex `.pair q` in `altSixBlowupGraph a` has degree
`(∑ i ∈ q.1.toFinset, a i) + 12`. -/
theorem altSixBlowupGraph_degree_pair (a : Fin 6 → ℕ) (q : PairVert 6) :
    (altSixBlowupGraph a).degree (.pair q) = (∑ i ∈ q.1.toFinset, a i) + 12 := by
  classical
  let e : (Σ i : q.1.toFinset, Fin (a i.1)) ⊕ {F : altSixOrbit // q.1 ∈ F.1.edgeSet} ≃
      (altSixBlowupGraph a).neighborSet (.pair q) :=
    { toFun := fun
        | Sum.inl ⟨⟨i, hi⟩, u⟩ => ⟨.port i u, by simp [Sym2.mem_toFinset.mp hi]⟩
        | Sum.inr ⟨F, hF⟩ => ⟨.sel F, hF⟩
      invFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .port i u, hv => Sum.inl ⟨⟨i, Sym2.mem_toFinset.mpr hv⟩, u⟩
        | .pair _, hv => False.elim (by simp at hv)
        | .sel F, hv => Sum.inr ⟨F, hv⟩
      left_inv := fun x ↦ by rcases x with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨_, _⟩ | q' | F <;> [rfl; exact False.elim (by simp at hv); rfl] }
  have hport : Fintype.card (Σ i : q.1.toFinset, Fin (a i.1)) = ∑ i ∈ q.1.toFinset, a i := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    exact Finset.sum_coe_sort q.1.toFinset a
  have hsel : Fintype.card {F : altSixOrbit // q.1 ∈ F.1.edgeSet} = 12 := by
    rw [← altSixPairFreq_val q, altSixPairFreq, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨F, hF⟩ ↦ ⟨F.1, Finset.mem_filter.mpr ⟨F.2, hF⟩⟩
        invFun := fun ⟨F, hF⟩ ↦ ⟨⟨F, (Finset.mem_filter.mp hF).1⟩, (Finset.mem_filter.mp hF).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_sum,
    hport, hsel]

/-- Every selector vertex in `altSixBlowupGraph a` has degree `40`. -/
theorem altSixBlowupGraph_degree_sel (a : Fin 6 → ℕ) (F : altSixOrbit) :
    (altSixBlowupGraph a).degree (.sel F) = 40 := by
  classical
  let e : (altSixBlowupGraph a).neighborSet (.sel F) ≃ altSixSelGraph.neighborSet (.sel F) :=
    { toFun := fun ⟨v, hv⟩ ↦ match v, hv with
        | .port _ _, hv => False.elim (by simp at hv)
        | .pair q, hv => ⟨.pair q, hv⟩
        | .sel F', hv => ⟨.sel F', hv⟩
      invFun := fun ⟨w, hw⟩ ↦ match w, hw with
        | .port _, hw => False.elim (by simp at hw)
        | .pair q, hw => ⟨.pair q, hw⟩
        | .sel F', hw => ⟨.sel F', hw⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rcases v with ⟨_, _⟩ | q | F' <;> [exact False.elim (by simp at hv); rfl; rfl]
      right_inv := fun ⟨w, hw⟩ ↦ by
        rcases w with _ | q | F' <;> [exact False.elim (by simp at hw); rfl; rfl] }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
    SimpleGraph.card_neighborSet_eq_degree, altSixSelGraph_degree_sel]

/-- Permuting port-class sizes preserves the degree sequence of `altSixBlowupGraph`. -/
theorem altSixBlowupGraph_sameDegreeSequence_of_perm {a b : Fin 6 → ℕ}
    (σ : Equiv.Perm (Fin 6)) (hperm : ∀ i, a i = b (σ i)) :
    SimpleGraph.SameDegreeSequence (altSixBlowupGraph a) (altSixBlowupGraph b) := by
  classical
  let e : AltSixBlowupVertex a ≃ AltSixBlowupVertex b :=
    { toFun := fun
        | .port i u => .port (σ i) (Fin.cast (hperm i) u)
        | .pair q => .pair (permPair σ q)
        | .sel F => .sel F
      invFun := fun
        | .port j v =>
            .port (σ.symm j)
              (Fin.cast ((congrArg b (σ.apply_symm_apply j).symm).trans (hperm (σ.symm j)).symm) v)
        | .pair q => .pair (permPair σ.symm q)
        | .sel F => .sel F
      left_inv := fun x ↦ by
        rcases x with ⟨i, u⟩ | q | F <;>
          [exact altSixBlowupPort_eq_of_eq (σ.symm_apply_apply i) rfl; simp; rfl]
      right_inv := fun y ↦ by
        rcases y with ⟨j, v⟩ | q | F <;>
          [exact altSixBlowupPort_eq_of_eq (σ.apply_symm_apply j) rfl; simp; rfl] }
  refine SimpleGraph.sameDegreeSequence_of_equiv_ncard e fun v ↦ ?_
  rw [SimpleGraph.ncard_neighborSet, SimpleGraph.ncard_neighborSet]
  rcases v with ⟨i, u⟩ | q | F
  · change (altSixBlowupGraph a).degree (.port i u) =
      (altSixBlowupGraph b).degree (.port (σ i) (Fin.cast (hperm i) u))
    rw [altSixBlowupGraph_degree_port, altSixBlowupGraph_degree_port]
  · change (altSixBlowupGraph a).degree (.pair q) =
      (altSixBlowupGraph b).degree (.pair (permPair σ q))
    rw [altSixBlowupGraph_degree_pair, altSixBlowupGraph_degree_pair]
    have hto : (permPair σ q).1.toFinset = q.1.toFinset.image σ := by
      ext j; simp [Sym2.mem_toFinset, Sym2.mem_map]
    rw [hto, Finset.sum_image (fun x _ y _ h ↦ σ.injective h)]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hperm i
  · change (altSixBlowupGraph a).degree (.sel F) = (altSixBlowupGraph b).degree (.sel F)
    rw [altSixBlowupGraph_degree_sel, altSixBlowupGraph_degree_sel]

/-- Extend an even permutation `σ` with `∀ i, a i = b (σ i)` to a graph isomorphism
`altSixBlowupGraph a ≃g altSixBlowupGraph b`. -/
noncomputable def altSixBlowupIsoOfEvenPerm {a b : Fin 6 → ℕ}
    (σ : Equiv.Perm (Fin 6)) (hσ : Equiv.Perm.sign σ = 1) (hab : ∀ i, a i = b (σ i)) :
    altSixBlowupGraph a ≃g altSixBlowupGraph b where
  toFun
    | .port i u => .port (σ i) (Fin.cast (hab i) u)
    | .pair q => .pair (permPair σ q)
    | .sel F => .sel ⟨permMap σ F.1, permMap_mem_altSixOrbit_of_even hσ F.2⟩
  invFun
    | .port j v =>
        .port (σ.symm j)
          (Fin.cast ((congrArg b (σ.apply_symm_apply j).symm).trans (hab (σ.symm j)).symm) v)
    | .pair q => .pair (permPair σ.symm q)
    | .sel F => .sel ⟨permMap σ⁻¹ F.1, permMap_mem_altSixOrbit_of_even (by simp [hσ]) F.2⟩
  left_inv x := by
    rcases x with ⟨i, u⟩ | q | F <;>
      [exact altSixBlowupPort_eq_of_eq (σ.symm_apply_apply i) rfl; simp; simp]
  right_inv y := by
    rcases y with ⟨j, v⟩ | q | F <;>
      [exact altSixBlowupPort_eq_of_eq (σ.apply_symm_apply j) rfl; simp; simp]
  map_rel_iff' := by
    intro x y
    rcases x with ⟨i, u⟩ | q | F <;> rcases y with ⟨j, v⟩ | q' | F'
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · change altSixSelGraph.Adj
        (.sel ⟨permMap σ F.1, permMap_mem_altSixOrbit_of_even hσ F.2⟩)
        (.sel ⟨permMap σ F'.1, permMap_mem_altSixOrbit_of_even hσ F'.2⟩) ↔
          altSixSelGraph.Adj (.sel F) (.sel F')
      simp only [altSixSelGraph_adj_sel_sel]
      exact not_congr ⟨fun h ↦ Subtype.ext (permMap_injective σ (congrArg Subtype.val h)),
        fun h ↦ by subst h; rfl⟩

private lemma altSix_pair_sep {i j : Fin 6} (hij : i ≠ j) :
    ∃ q : PairVert 6, i ∈ q.1 ∧ j ∉ q.1 := by
  revert i j hij; decide

private lemma altSix_pair_out_fst_mem (q : PairVert 6) : q.1.out.1 ∈ q.1 := by
  have h := Sym2.mem_mk_left q.1.out.1 q.1.out.2
  rwa [Sym2.mk_fst_out_snd_out] at h

/-- Every vertex in `altSixOrbit` has at least one distinct companion (`|altSixOrbit| = 36 > 1`).
-/
theorem exists_ne_altSixOrbit (F : altSixOrbit) : ∃ F' : altSixOrbit, F' ≠ F := by
  classical
  have hcard : 1 < Fintype.card altSixOrbit := by rw [Fintype.card_coe, altSixOrbit_card]; omega
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hcard
  exact if hx : x = F then ⟨y, hx ▸ hxy.symm⟩ else ⟨x, hx⟩

private lemma isFalseTwin_altSix_port_same (a : Fin 6 → ℕ) (i : Fin 6) (u₁ u₂ : Fin (a i)) :
    IsFalseTwin (altSixBlowupGraph a) (.port i u₁) (.port i u₂) := by
  rw [isFalseTwin_iff_neighborSet_eq]
  ext w; rcases w with ⟨j, v⟩ | q | F <;> simp

private lemma isFalseTwin_altSix_port_port_iff {a : Fin 6 → ℕ} {i j : Fin 6}
    (u : Fin (a i)) (v : Fin (a j)) :
    IsFalseTwin (altSixBlowupGraph a) (.port i u) (.port j v) ↔ i = j := by
  constructor
  · intro hft
    by_contra hij
    obtain ⟨q, hqi, hqj⟩ := altSix_pair_sep hij
    have hiff := hft.adj_iff (.pair q)
    simp only [altSixBlowupGraph_adj_port_pair] at hiff
    exact hqj (hiff.mp hqi)
  · rintro rfl; exact isFalseTwin_altSix_port_same a i u v

private lemma hasNontrivialFalseTwin_altSix_iff {a : Fin 6 → ℕ} (ha : ∀ i, 2 ≤ a i)
    (v : AltSixBlowupVertex a) :
    HasNontrivialFalseTwin (altSixBlowupGraph a) v ↔ ∃ i u, v = .port i u := by
  have ha1 : ∀ i, 1 ≤ a i := fun i ↦ Nat.le_trans (by omega) (ha i)
  constructor
  · rintro ⟨w, hne, hft⟩
    rcases v with ⟨i, u⟩ | q | F
    · exact ⟨i, u, rfl⟩
    · exfalso
      rcases w with ⟨i, u⟩ | q' | F
      · have hiff := hft.adj_iff (.port q.1.out.1 ⟨0, ha1 _⟩)
        simp [altSix_pair_out_fst_mem q] at hiff
      · obtain ⟨i, hi⟩ : ∃ i : Fin 6, i ∈ q.1 ↔ i ∉ q'.1 := by
          by_contra hall; push Not at hall
          exact hne (congrArg AltSixBlowupVertex.pair
            (Subtype.ext (Sym2.ext fun x ↦ by have := hall x; tauto)))
        have hiff := hft.adj_iff (.port i ⟨0, ha1 i⟩)
        simp only [altSixBlowupGraph_adj_pair_port] at hiff
        tauto
      · have hiff := hft.adj_iff (.port q.1.out.1 ⟨0, ha1 _⟩)
        simp [altSix_pair_out_fst_mem q] at hiff
    · exfalso
      rcases w with ⟨i, u⟩ | q | F'
      · obtain ⟨F', hF'⟩ := exists_ne_altSixOrbit F
        have hiff := hft.adj_iff (.sel F')
        simp only [altSixBlowupGraph_adj_sel_sel, altSixBlowupGraph_adj_port_sel,
          iff_false, not_not] at hiff
        exact hF' hiff.symm
      · have hiff := hft.adj_iff (.port q.1.out.1 ⟨0, ha1 _⟩)
        simp [altSix_pair_out_fst_mem q] at hiff
      · exact hft.not_adj ((altSixBlowupGraph_adj_sel_sel a F F').mpr
          fun h ↦ hne (congrArg AltSixBlowupVertex.sel h.symm))
  · rintro ⟨i, u, rfl⟩
    have h2 : 2 ≤ a i := ha i
    let v' : Fin (a i) := if h0 : u.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hv' : v' ≠ u := by
      dsimp [v']; split_ifs with h0
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; exact h0 (congrArg Fin.val h).symm
    exact ⟨.port i v', fun h ↦ hv' (Fin.ext (altSixBlowupPort_inj_val h).2),
      isFalseTwin_altSix_port_same a i u v'⟩

/-- Isomorphism criterion for blowups of the alternative 6-port selector: when `∀ i, 2 ≤ a i`
and `∀ i, 2 ≤ b i`, `altSixBlowupGraph a ≃g altSixBlowupGraph b` iff an even permutation `σ`
matches `a` and `b`. -/
theorem altSixBlowup_iso_iff {a b : Fin 6 → ℕ} (ha : ∀ i, 2 ≤ a i) (hb : ∀ i, 2 ≤ b i) :
    Nonempty (altSixBlowupGraph a ≃g altSixBlowupGraph b) ↔
      ∃ σ : Equiv.Perm (Fin 6), Equiv.Perm.sign σ = 1 ∧ ∀ i, a i = b (σ i) := by
  classical
  constructor
  · rintro ⟨φ⟩
    have ha1 : ∀ i, 1 ≤ a i := fun i ↦ Nat.le_trans (by omega) (ha i)
    have hb1 : ∀ i, 1 ≤ b i := fun i ↦ Nat.le_trans (by omega) (hb i)
    have hport : ∀ (g : altSixBlowupGraph a ≃g altSixBlowupGraph b) (i : Fin 6) (u : Fin (a i)),
        ∃ j : Fin 6, ∃ v : Fin (b j), g (.port i u) = .port j v := fun g i u ↦
      (hasNontrivialFalseTwin_altSix_iff hb _).mp
        ((Iso.hasNontrivialFalseTwin_iff g (.port i u)).mpr
          ((hasNontrivialFalseTwin_altSix_iff ha (.port i u)).mpr ⟨i, u, rfl⟩))
    have hport_inv : ∀ (i : Fin 6) (v : Fin (b i)),
        ∃ j : Fin 6, ∃ u : Fin (a j), φ.symm (.port i v) = .port j u := fun i v ↦
      (hasNontrivialFalseTwin_altSix_iff ha _).mp
        ((Iso.hasNontrivialFalseTwin_iff φ.symm (.port i v)).mpr
          ((hasNontrivialFalseTwin_altSix_iff hb (.port i v)).mpr ⟨i, v, rfl⟩))
    let f : Fin 6 → Fin 6 := fun i ↦ (hport φ i ⟨0, ha1 i⟩).choose
    have hf : ∀ (i : Fin 6) (u : Fin (a i)),
        ∃ v : Fin (b (f i)), φ (.port i u) = .port (f i) v := by
      intro i u
      obtain ⟨v0, hv0⟩ := (hport φ i ⟨0, ha1 i⟩).choose_spec
      obtain ⟨j, v, hv⟩ := hport φ i u
      have hft_b : IsFalseTwin (altSixBlowupGraph b) (.port (f i) v0) (.port j v) := by
        rw [← hv0, ← hv]
        exact (Iso.isFalseTwin_iff φ (.port i ⟨0, ha1 i⟩) (.port i u)).mpr
          (isFalseTwin_altSix_port_same a i _ u)
      have hfj : f i = j := (isFalseTwin_altSix_port_port_iff v0 v).mp hft_b
      subst hfj; exact ⟨v, hv⟩
    let g : Fin 6 → Fin 6 := fun j ↦ (hport_inv j ⟨0, hb1 j⟩).choose
    have hg : ∀ (j : Fin 6) (v : Fin (b j)),
        ∃ u : Fin (a (g j)), φ.symm (.port j v) = .port (g j) u := by
      intro j v
      obtain ⟨u0, hu0⟩ := (hport_inv j ⟨0, hb1 j⟩).choose_spec
      obtain ⟨i, u, hu⟩ := hport_inv j v
      have hft_a : IsFalseTwin (altSixBlowupGraph a) (.port (g j) u0) (.port i u) := by
        rw [← hu0, ← hu]
        exact (Iso.isFalseTwin_iff φ.symm (.port j ⟨0, hb1 j⟩) (.port j v)).mpr
          (isFalseTwin_altSix_port_same b j _ v)
      have hgi : g j = i := (isFalseTwin_altSix_port_port_iff u0 u).mp hft_a
      subst hgi; exact ⟨u, hu⟩
    let τ : Equiv.Perm (Fin 6) :=
      { toFun := f, invFun := g
        left_inv := fun i ↦ by
          obtain ⟨v, hv⟩ := hf i ⟨0, ha1 i⟩
          obtain ⟨u, hu⟩ := hg (f i) v
          have h := congrArg φ.symm hv; rw [φ.symm_apply_apply, hu] at h
          exact (altSixBlowupPort_inj_val h).1.symm
        right_inv := fun j ↦ by
          obtain ⟨u, hu⟩ := hg j ⟨0, hb1 j⟩
          obtain ⟨v, hv⟩ := hf (g j) u
          have h := congrArg φ hu; rw [φ.apply_symm_apply, hv] at h
          exact (altSixBlowupPort_inj_val h).1.symm }
    have hab : ∀ i, a i = b (τ i) := fun i ↦ by
      refine Fintype.card_fin (a i) ▸ Fintype.card_fin (b (τ i)) ▸ ?_
      refine Fintype.card_congr
        { toFun := fun u ↦ (hf i u).choose
          invFun := fun v ↦ Fin.cast (congrArg a (τ.symm_apply_apply i)) (hg (τ i) v).choose
          left_inv := fun u ↦ by
            have hv := (hf i u).choose_spec
            have hu' := (hg (τ i) (hf i u).choose).choose_spec
            have h := congrArg φ.symm hv; rw [φ.symm_apply_apply] at h
            change AltSixBlowupVertex.port i u = φ.symm (.port (τ i) (hf i u).choose) at h
            rw [hu'] at h; exact Fin.ext (altSixBlowupPort_inj_val h).2.symm
          right_inv := fun v ↦ by
            let u' := Fin.cast (congrArg a (τ.symm_apply_apply i)) (hg (τ i) v).choose
            have hu' := (hg (τ i) v).choose_spec
            have hv' := (hf i u').choose_spec
            have hport : (AltSixBlowupVertex.port i u' : AltSixBlowupVertex a) =
                .port (τ.symm (τ i)) (hg (τ i) v).choose :=
              altSixBlowupPort_eq_of_eq (τ.symm_apply_apply i).symm rfl
            have h := congrArg φ (hport.trans hu'.symm); rw [φ.apply_symm_apply] at h
            change φ (.port i u') = AltSixBlowupVertex.port (τ i) v at h
            rw [hv'] at h; exact Fin.ext (altSixBlowupPort_inj_val h).2 }
    have hpair_a : ∀ q : PairVert 6, ∃ q' : PairVert 6, φ (.pair q) = .pair q' := fun q ↦ by
      rcases h : φ (.pair q) with ⟨j, v⟩ | q' | F
      · have hft := (hasNontrivialFalseTwin_altSix_iff hb _).mpr ⟨j, v, rfl⟩
        rw [← h, Iso.hasNontrivialFalseTwin_iff φ] at hft
        obtain ⟨_, _, hq⟩ := (hasNontrivialFalseTwin_altSix_iff ha (.pair q)).mp hft
        cases hq
      · exact ⟨q', rfl⟩
      · have hadj : (altSixBlowupGraph a).Adj (.port q.1.out.1 ⟨0, ha1 _⟩) (.pair q) := by
          simp [altSix_pair_out_fst_mem q]
        have hadj' := φ.map_rel_iff.mpr hadj
        obtain ⟨v, hv⟩ := hf q.1.out.1 ⟨0, ha1 _⟩
        rw [hv, h] at hadj'; simp at hadj'
    have hsel_a : ∀ F : altSixOrbit, ∃ F' : altSixOrbit, φ (.sel F) = .sel F' := fun F ↦ by
      rcases h : φ (.sel F) with ⟨j, v⟩ | q' | F'
      · have hft := (hasNontrivialFalseTwin_altSix_iff hb _).mpr ⟨j, v, rfl⟩
        rw [← h, Iso.hasNontrivialFalseTwin_iff φ] at hft
        obtain ⟨_, _, hF⟩ := (hasNontrivialFalseTwin_altSix_iff ha (.sel F)).mp hft
        cases hF
      · have hadj : (altSixBlowupGraph b).Adj (.pair q') (.port q'.1.out.1 ⟨0, hb1 _⟩) := by
          simp [altSix_pair_out_fst_mem q']
        have hadj' := φ.symm.map_rel_iff.mpr hadj
        have hsymm : φ.symm (.pair q') = .sel F := by rw [← h, φ.symm_apply_apply]
        obtain ⟨u, hu⟩ := hg q'.1.out.1 ⟨0, hb1 _⟩
        rw [hsymm, hu] at hadj'; simp at hadj'
      · exact ⟨F', rfl⟩
    let liftA : AltSixSelVertex → AltSixBlowupVertex a
      | .port i => .port i ⟨0, ha1 i⟩ | .pair q => .pair q | .sel F => .sel F
    let liftB : AltSixSelVertex → AltSixBlowupVertex b
      | .port j => .port j ⟨0, hb1 j⟩ | .pair q => .pair q | .sel F => .sel F
    let ψ : altSixSelGraph ≃g altSixSelGraph :=
      { toFun := fun x ↦ projToAltSixSel (φ (liftA x))
        invFun := fun y ↦ projToAltSixSel (φ.symm (liftB y))
        left_inv := fun x ↦ by
          rcases x with i | q | F
          · obtain ⟨v, hv⟩ := hf i ⟨0, ha1 i⟩
            change projToAltSixSel (φ.symm (liftB (projToAltSixSel (φ (.port i ⟨0, ha1 i⟩))))) =
              .port i
            rw [hv, projToAltSixSel_port]
            obtain ⟨u, hu⟩ := hg (τ i) ⟨0, hb1 (τ i)⟩
            change projToAltSixSel (φ.symm (.port (τ i) ⟨0, hb1 (τ i)⟩)) = .port i
            rw [hu, projToAltSixSel_port]
            exact congrArg AltSixSelVertex.port (τ.symm_apply_apply i)
          · obtain ⟨q', hq'⟩ := hpair_a q
            change projToAltSixSel (φ.symm (liftB (projToAltSixSel (φ (.pair q))))) = .pair q
            rw [hq', projToAltSixSel_pair]
            change projToAltSixSel (φ.symm (.pair q')) = .pair q
            rw [← hq', φ.symm_apply_apply, projToAltSixSel_pair]
          · obtain ⟨F', hF'⟩ := hsel_a F
            change projToAltSixSel (φ.symm (liftB (projToAltSixSel (φ (.sel F))))) = .sel F
            rw [hF', projToAltSixSel_sel]
            change projToAltSixSel (φ.symm (.sel F')) = .sel F
            rw [← hF', φ.symm_apply_apply, projToAltSixSel_sel]
        right_inv := fun y ↦ by
          rcases y with j | q' | F'
          · obtain ⟨u, hu⟩ := hg j ⟨0, hb1 j⟩
            change projToAltSixSel (φ (liftA (projToAltSixSel (φ.symm (.port j ⟨0, hb1 j⟩))))) =
              .port j
            rw [hu, projToAltSixSel_port]
            obtain ⟨v, hv⟩ := hf (τ.symm j) ⟨0, ha1 (τ.symm j)⟩
            change projToAltSixSel (φ (.port (τ.symm j) ⟨0, ha1 (τ.symm j)⟩)) = .port j
            rw [hv, projToAltSixSel_port]
            exact congrArg AltSixSelVertex.port (τ.apply_symm_apply j)
          · have hqb : ∃ q : PairVert 6, φ.symm (.pair q') = .pair q := by
              rcases h : φ.symm (.pair q') with ⟨i, u₀⟩ | q | F
              · have hft := (hasNontrivialFalseTwin_altSix_iff ha _).mpr ⟨i, u₀, rfl⟩
                rw [← h, Iso.hasNontrivialFalseTwin_iff φ.symm] at hft
                obtain ⟨_, _, hq⟩ := (hasNontrivialFalseTwin_altSix_iff hb (.pair q')).mp hft
                cases hq
              · exact ⟨q, rfl⟩
              · have hadj : (altSixBlowupGraph b).Adj (.port q'.1.out.1 ⟨0, hb1 _⟩) (.pair q') := by
                  simp [altSix_pair_out_fst_mem q']
                have hadj' := φ.symm.map_rel_iff.mpr hadj
                obtain ⟨u₀, hu₀⟩ := hg q'.1.out.1 ⟨0, hb1 _⟩
                rw [hu₀, h] at hadj'; simp at hadj'
            obtain ⟨q, hq⟩ := hqb
            change projToAltSixSel (φ (liftA (projToAltSixSel (φ.symm (.pair q'))))) = .pair q'
            rw [hq, projToAltSixSel_pair]
            change projToAltSixSel (φ (.pair q)) = .pair q'
            rw [← hq, φ.apply_symm_apply, projToAltSixSel_pair]
          · have hFb : ∃ F : altSixOrbit, φ.symm (.sel F') = .sel F := by
              rcases h : φ.symm (.sel F') with ⟨i, u₀⟩ | q | F
              · have hft := (hasNontrivialFalseTwin_altSix_iff ha _).mpr ⟨i, u₀, rfl⟩
                rw [← h, Iso.hasNontrivialFalseTwin_iff φ.symm] at hft
                obtain ⟨_, _, hF⟩ := (hasNontrivialFalseTwin_altSix_iff hb (.sel F')).mp hft
                cases hF
              · have hadj : (altSixBlowupGraph a).Adj (.pair q) (.port q.1.out.1 ⟨0, ha1 _⟩) := by
                  simp [altSix_pair_out_fst_mem q]
                have hadj' := φ.map_rel_iff.mpr hadj
                have hfwd : φ (.pair q) = .sel F' := by rw [← h, φ.apply_symm_apply]
                obtain ⟨v₀, hv₀⟩ := hf q.1.out.1 ⟨0, ha1 _⟩
                rw [hfwd, hv₀] at hadj'; simp at hadj'
              · exact ⟨F, rfl⟩
            obtain ⟨F, hF⟩ := hFb
            change projToAltSixSel (φ (liftA (projToAltSixSel (φ.symm (.sel F'))))) = .sel F'
            rw [hF, projToAltSixSel_sel]
            change projToAltSixSel (φ (.sel F)) = .sel F'
            rw [← hF, φ.apply_symm_apply, projToAltSixSel_sel]
        map_rel_iff' := by
          intro x y
          change altSixSelGraph.Adj (projToAltSixSel (φ (liftA x)))
            (projToAltSixSel (φ (liftA y))) ↔ altSixSelGraph.Adj x y
          have hprojA : ∀ z : AltSixSelVertex, projToAltSixSel (liftA z) = z := fun z ↦ by
            cases z <;> rfl
          change (altSixBlowupGraph b).Adj (φ (liftA x)) (φ (liftA y)) ↔
            altSixSelGraph.Adj x y
          rw [φ.map_rel_iff]
          change altSixSelGraph.Adj (projToAltSixSel (liftA x)) (projToAltSixSel (liftA y)) ↔
            altSixSelGraph.Adj x y
          rw [hprojA x, hprojA y] }
    have hψ_port : ∀ i : Fin 6, ψ (.port i) = .port (τ i) := fun i ↦ by
      obtain ⟨v, hv⟩ := hf i ⟨0, ha1 i⟩
      change projToAltSixSel (φ (.port i ⟨0, ha1 i⟩)) = .port (τ i)
      rw [hv, projToAltSixSel_port]; rfl
    exact ⟨τ, (altSixSel_portPerm_iff τ).mp ⟨ψ, hψ_port⟩, hab⟩
  · rintro ⟨σ, hσ, hab⟩
    exact ⟨altSixBlowupIsoOfEvenPerm σ hσ hab⟩

/-- Deleting a port vertex `.port j u` from `altSixBlowupGraph a` yields a card isomorphic to
`altSixBlowupGraph (Function.update a j (a j - 1))`. -/
noncomputable def altSixBlowupVertexCardPortIso (a : Fin 6 → ℕ) (j : Fin 6) (u : Fin (a j)) :
    (altSixBlowupGraph a).vertexCard (.port j u) ≃g
      altSixBlowupGraph (Function.update a j (a j - 1)) := by
  classical
  let a' : Fin 6 → ℕ := Function.update a j (a j - 1)
  have hcard : Fintype.card {v : Fin (a j) // v ≠ u} = a' j := by
    have hcomp := Fintype.card_subtype_compl (fun v : Fin (a j) ↦ v = u)
    have huniq : Fintype.card {v : Fin (a j) // v = u} = 1 := Fintype.card_unique
    have hsub : Fintype.card {v : Fin (a j) // v ≠ u} = Fintype.card {v : Fin (a j) // ¬ v = u} :=
      Fintype.card_congr (Equiv.refl _)
    rw [hsub, hcomp, huniq, Fintype.card_fin]
    exact (Function.update_self j (a j - 1) a).symm
  let ePortJ : {v : Fin (a j) // v ≠ u} ≃ Fin (a' j) :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_fin] using hcard)
  let toFun : {w : AltSixBlowupVertex a // w ≠ .port j u} → AltSixBlowupVertex a' :=
    fun ⟨w, hw⟩ ↦ match w, hw with
    | .port i v, hw =>
        if hij : i = j then
          .port j (ePortJ ⟨Fin.cast (congrArg a hij) v, fun h ↦ hw
            (altSixBlowupPort_eq_of_eq hij (by simpa using congrArg Fin.val h))⟩)
        else .port i (Fin.cast (Function.update_of_ne hij (a j - 1) a).symm v)
    | .pair q, _ => .pair q
    | .sel F, _ => .sel F
  let invFun : AltSixBlowupVertex a' → {w : AltSixBlowupVertex a // w ≠ .port j u} := fun z ↦
    match z with
    | .port i v =>
        if hij : i = j then
          let p := ePortJ.symm (Fin.cast (congrArg a' hij) v)
          ⟨.port j p.1, fun h ↦ p.2 (Fin.ext (altSixBlowupPort_inj_val h).2)⟩
        else ⟨.port i (Fin.cast (Function.update_of_ne hij (a j - 1) a) v),
          fun h ↦ hij (altSixBlowupPort_inj_val h).1⟩
    | .pair q => ⟨.pair q, by simp⟩
    | .sel F => ⟨.sel F, by simp⟩
  have hproj_to : ∀ x : {w : AltSixBlowupVertex a // w ≠ .port j u},
      projToAltSixSel (toFun x) = projToAltSixSel x.1 := by
    rintro ⟨w, hw⟩; rcases w with ⟨i, v⟩ | q | F
    · by_cases hij : i = j <;> simp [toFun, hij]
    · rfl
    · rfl
  refine
    { toFun := toFun, invFun := invFun
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by
        rcases w with ⟨i, v⟩ | q | F <;> [by_cases hij : i = j; rfl; rfl]
        · subst hij; simp [toFun, invFun]
        · simp [toFun, invFun, hij])
      right_inv := fun z ↦ by
        rcases z with ⟨i, v⟩ | q | F <;> [by_cases hij : i = j; rfl; rfl]
        · subst hij; simp [invFun, toFun]
        · simp [invFun, toFun, hij]
      map_rel_iff' := fun {x y} ↦ by
        change altSixSelGraph.Adj (projToAltSixSel (toFun x)) (projToAltSixSel (toFun y)) ↔
          altSixSelGraph.Adj (projToAltSixSel x.1) (projToAltSixSel y.1)
        rw [hproj_to x, hproj_to y] }

end AltSixBlowup

end Papers.arxiv_2608_11930
