module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Lóránt Nagy, Balázs Patkós,
   "Chain Covers in the Boolean Lattice", arXiv:2606.29385, https://arxiv.org/abs/2606.29385.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import Papers.arxiv_2606_29385.Defs
public import Papers.arxiv_2606_29385.LayeredBound
public import Papers.arxiv_2606_29385.LehmerParityTV

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 & Theorem 1.5: Near-Maximal Chain Covers via Subcube Hitting Sets

This module formalizes Section 3.2 and Theorem 1.5 of
Nagy and Patkós, *"Chain Covers in the Boolean Lattice"* (`arXiv:2606.29385`,
`chain_covers.tex:198-215, 538-783`):

1. **Subcube hitting sets, density, and limit (`chain_covers.tex:199-203, 546-559`)**:
   - `IsSubcubeHittingSet m d H`: every $d$-dimensional subcube of $Q_m = \{0, 1\}^m$ meets $H$.
   - `subcubeHittingNumber m d` ($g(m, d)$), `subcubeHittingDensity m d`
     ($\gamma_d(m) = g(m, d) / 2^m$), and `subcubeHittingLimit d` ($\gamma_d = \lim_m \gamma_d(m)$).
   - Coordinate permutation invariance (`isSubcubeHittingSet_image_comp_perm_iff`), facet
     monotonicity (`subcubeHittingDensity_le_succ`), existence of the limit
     (`tendsto_subcubeHittingDensity`), the modulo-$(d + 1)$ layer upper bound
     (`subcubeHittingDensity_le_inv_succ`, `subcubeHittingLimit_le_inv_succ`), and the exact
     value $\gamma_1 = 1 / 2$ (`subcubeHittingLimit_one`).
2. **Lower bound — Equation (1) (`chain_covers.tex:578-601`)**:
   - `adjacentPairSwapPerm`, orbit subcube hitting
     (`isSubcubeHittingSet_orbit_of_isPermChainCover`),
     and `chainCoverNumber_near_maximal_lower_bound`: for $d \ge 1$ and $2d + 1 \le n$,
     $\gamma_d(\lfloor n / 2 \rfloor) \cdot n! \le N(n, n - d - 1)$.
3. **Subcube covering via inverse Lehmer code (`chain_covers.tex:647-700`)**:
   - `isPermChainCover_lehmerParityFilter`: for any $d \le n$ and $d$-subcube hitting set
     $H \subseteq Q_n$, $\mathcal{F}(H) = \{\pi \in S_{n+1} : P(\pi) \in H\}$ covers all strict
     $(n - d)$-chains in $B_{n+1}$.
   - `chainCoverNumber_near_maximal_upper_bound`:
     $N(n + 1, n - d) / (n + 1)! \le \gamma_d(n) + 2 \, d_{\mathrm{TV}}(\mu_n, \nu_n)$.
4. **Theorem 1.5 (`\label{thm:near-maximal-gamma}`, `chain_covers.tex:198-212, 775-782`)**:
   - `near_maximal_chainCover_tendsto_of_tendsto`, `near_maximal_chainCover_asymptotic_of_tendsto`,
     `near_maximal_chainCover_tendsto`, and `near_maximal_chainCover_tendsto_sub_t`.
-/

public section

open Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2606_29385

/-! ### 1. Subcube hitting sets $g(m, d)$, density $\gamma_d(m)$, and limit $\gamma_d$ -/

/-- A subset $H \subseteq Q_m = \{0, 1\}^m$ is a $d$-subcube hitting set if it intersects every
$d$-dimensional subcube of $Q_m$ (`chain_covers.tex:199, 546`). -/
def IsSubcubeHittingSet (m d : ℕ) (H : Finset (Fin m → Bool)) : Prop :=
  ∀ c : Subcube (Fin m), c.dim = d → ∃ x ∈ H, x ∈ c.verts

lemma isSubcubeHittingSet_def (m d : ℕ) (H : Finset (Fin m → Bool)) :
    IsSubcubeHittingSet m d H =
      (∀ c : Subcube (Fin m), c.dim = d → ∃ x ∈ H, x ∈ c.verts) := by
  rfl

@[simp]
lemma isSubcubeHittingSet_iff {m d : ℕ} {H : Finset (Fin m → Bool)} :
    IsSubcubeHittingSet m d H ↔
      ∀ c : Subcube (Fin m), c.dim = d → ∃ x ∈ H, x ∈ c.verts := by
  rfl

/-- The full hypercube `univ` hits every subcube. -/
theorem isSubcubeHittingSet_univ (m d : ℕ) : IsSubcubeHittingSet m d univ :=
  fun c _ ↦ ⟨c.lowerVertex, mem_univ _, c.lowerVertex_mem_verts⟩

/-- The minimum cardinality $g(m, d)$ (`subcubeHittingNumber m d`) of a $d$-subcube hitting set in
$Q_m$ (`chain_covers.tex:199, 546`). -/
noncomputable def subcubeHittingNumber (m d : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ H : Finset (Fin m → Bool), IsSubcubeHittingSet m d H ∧ #H = k}

lemma subcubeHittingNumber_def (m d : ℕ) :
    subcubeHittingNumber m d =
      sInf {k : ℕ | ∃ H : Finset (Fin m → Bool), IsSubcubeHittingSet m d H ∧ #H = k} := by
  rfl

theorem subcubeHittingNumber_le_of_isSubcubeHittingSet {m d : ℕ}
    {H : Finset (Fin m → Bool)} (hH : IsSubcubeHittingSet m d H) :
    subcubeHittingNumber m d ≤ #H :=
  Nat.sInf_le ⟨H, hH, rfl⟩

theorem exists_isSubcubeHittingSet_card_eq_subcubeHittingNumber (m d : ℕ) :
    ∃ H : Finset (Fin m → Bool),
      IsSubcubeHittingSet m d H ∧ #H = subcubeHittingNumber m d := by
  have hne : {k : ℕ | ∃ H : Finset (Fin m → Bool), IsSubcubeHittingSet m d H ∧ #H = k}.Nonempty :=
    ⟨#(univ : Finset (Fin m → Bool)), univ, isSubcubeHittingSet_univ m d, rfl⟩
  exact Nat.sInf_mem hne

theorem le_subcubeHittingNumber_iff {m d k : ℕ} :
    k ≤ subcubeHittingNumber m d ↔
      ∀ H : Finset (Fin m → Bool), IsSubcubeHittingSet m d H → k ≤ #H := by
  constructor
  · intro hk H hH
    exact hk.trans (subcubeHittingNumber_le_of_isSubcubeHittingSet hH)
  · intro h
    rcases exists_isSubcubeHittingSet_card_eq_subcubeHittingNumber m d with ⟨H, hH, hcard⟩
    rw [← hcard]
    exact h H hH

theorem subcubeHittingNumber_eq_zero_of_lt {m d : ℕ} (hmd : m < d) :
    subcubeHittingNumber m d = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hemp : IsSubcubeHittingSet m d ∅ := by
    intro c hc
    have hle : c.dim ≤ m := by
      have h1 := (Subcube.isFiniteDim_of_finite (⊤ : Subcube (Fin m))).dim_mono (le_top (a := c))
      rw [Subcube.dim_top, Fintype.card_fin] at h1
      exact h1
    omega
  exact (subcubeHittingNumber_le_of_isSubcubeHittingSet hemp).trans (by simp)

/-- The subcube hitting density $\gamma_d(m) = g(m, d) / 2^m$ (`chain_covers.tex:548`). -/
noncomputable def subcubeHittingDensity (m d : ℕ) : ℝ :=
  (subcubeHittingNumber m d : ℝ) / (2 : ℝ) ^ m

lemma subcubeHittingDensity_def (m d : ℕ) :
    subcubeHittingDensity m d = (subcubeHittingNumber m d : ℝ) / (2 : ℝ) ^ m := by
  rfl

theorem subcubeHittingDensity_nonneg (m d : ℕ) : 0 ≤ subcubeHittingDensity m d := by
  rw [subcubeHittingDensity_def]
  positivity

theorem subcubeHittingDensity_le_one (m d : ℕ) : subcubeHittingDensity m d ≤ 1 := by
  rw [subcubeHittingDensity_def, div_le_one (by positivity)]
  have hle : subcubeHittingNumber m d ≤ 2 ^ m := by
    have h := subcubeHittingNumber_le_of_isSubcubeHittingSet (isSubcubeHittingSet_univ m d)
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h
  exact_mod_cast hle

theorem subcubeHittingDensity_eq_zero_of_lt {m d : ℕ} (hmd : m < d) :
    subcubeHittingDensity m d = 0 := by
  rw [subcubeHittingDensity_def, subcubeHittingNumber_eq_zero_of_lt hmd]
  simp

private def permuteSubcube {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : Subcube (Fin m)) :
    Subcube (Fin m) :=
  ⟨fun i ↦ c (σ.symm i)⟩

private lemma dim_permuteSubcube {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : Subcube (Fin m)) :
    (permuteSubcube σ c).dim = c.dim := by
  have hfree : (permuteSubcube σ c).freeSet = σ '' c.freeSet := by
    ext i
    simp only [Subcube.mem_freeSet_iff, permuteSubcube, Subcube.coe_mk, Set.mem_image]
    constructor
    · intro hi
      exact ⟨σ.symm i, hi, σ.apply_symm_apply i⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  rw [Subcube.dim_def, Subcube.dim_def, hfree, Set.ncard_image_of_injective _ σ.injective]

private lemma mem_verts_permuteSubcube_iff {m : ℕ} (σ : Equiv.Perm (Fin m))
    (c : Subcube (Fin m)) (x : Fin m → Bool) :
    x ∈ (permuteSubcube σ c).verts ↔ x ∘ σ ∈ c.verts := by
  simp only [Subcube.mem_verts_iff, permuteSubcube, Subcube.coe_mk, Function.comp_apply]
  constructor
  · intro h i b hci
    exact h (σ i) b (by simpa using hci)
  · intro h i b hci
    have := h (σ.symm i) b hci
    simpa using this

/-- **Coordinate permutation invariance** (`chain_covers.tex:692`):
$H \subseteq Q_m$ hits every $d$-subcube if and only if $\sigma(H) = \{x \circ \sigma : x \in H\}$
hits every $d$-subcube. -/
theorem isSubcubeHittingSet_image_comp_perm_iff {m d : ℕ} (σ : Equiv.Perm (Fin m))
    (H : Finset (Fin m → Bool)) :
    IsSubcubeHittingSet m d (H.image fun x ↦ x ∘ σ) ↔ IsSubcubeHittingSet m d H := by
  constructor
  · intro hH c hc
    have hc' : (permuteSubcube σ.symm c).dim = d := by rw [dim_permuteSubcube, hc]
    rcases hH (permuteSubcube σ.symm c) hc' with ⟨y, hy, hyv⟩
    rcases mem_image.mp hy with ⟨x, hxH, rfl⟩
    rw [mem_verts_permuteSubcube_iff] at hyv
    have heq : (x ∘ σ) ∘ σ.symm = x := funext fun i ↦ by simp
    exact ⟨x, hxH, heq ▸ hyv⟩
  · intro hH c hc
    have hc' : (permuteSubcube σ c).dim = d := by rw [dim_permuteSubcube, hc]
    rcases hH (permuteSubcube σ c) hc' with ⟨x, hxH, hxv⟩
    rw [mem_verts_permuteSubcube_iff] at hxv
    exact ⟨x ∘ σ, mem_image_of_mem _ hxH, hxv⟩

/-- **Facet averaging inequality** (`chain_covers.tex:552`):
$2 \cdot g(m, d) \le g(m + 1, d)$ for all $m, d \in \mathbb{N}$. -/
theorem two_mul_subcubeHittingNumber_le_succ (m d : ℕ) :
    2 * subcubeHittingNumber m d ≤ subcubeHittingNumber (m + 1) d := by
  rcases exists_isSubcubeHittingSet_card_eq_subcubeHittingNumber (m + 1) d with ⟨H, hH, hcard⟩
  let slice (b : Bool) : Finset (Fin (m + 1) → Bool) := H.filter fun x ↦ x (Fin.last m) = b
  let proj (b : Bool) : Finset (Fin m → Bool) := (slice b).image fun x i ↦ x i.castSucc
  have hhit : ∀ b : Bool, IsSubcubeHittingSet m d (proj b) := by
    intro b c hc
    let c' : Subcube (Fin (m + 1)) := ⟨Fin.lastCases (some b) (fun i ↦ c i)⟩
    have hfree : c'.freeSet = Fin.castSucc '' c.freeSet := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Subcube.mem_freeSet_iff, c', Subcube.coe_mk, Fin.lastCases_last,
          Set.mem_image, Option.some_ne_none, false_iff, not_exists, not_and]
        intro k _ hk
        exact Fin.castSucc_ne_last k hk
      · simp only [Subcube.mem_freeSet_iff, c', Subcube.coe_mk, Fin.lastCases_castSucc,
          Set.mem_image]
        exact ⟨fun hi ↦ ⟨i, hi, rfl⟩, fun ⟨k, hk, hki⟩ ↦ Fin.castSucc_injective _ hki ▸ hk⟩
    have hdim : c'.dim = d := by
      rw [Subcube.dim_def, hfree, Set.ncard_image_of_injective _ (Fin.castSucc_injective m),
        ← Subcube.dim_def, hc]
    rcases hH c' hdim with ⟨x, hxH, hxv⟩
    have hxlast : x (Fin.last m) = b := hxv (Fin.last m) b (by simp [c'])
    refine ⟨fun i ↦ x i.castSucc, mem_image_of_mem _ (mem_filter.mpr ⟨hxH, hxlast⟩), ?_⟩
    intro i b' hci
    exact hxv i.castSucc b' (by simpa [c'] using hci)
  have hcard_proj : ∀ b : Bool, #(proj b) = #(slice b) := by
    intro b
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    rw [mem_coe, mem_filter] at hx hy
    funext j
    refine Fin.lastCases ?_ (fun i ↦ congrFun hxy i) j
    rw [hx.2, hy.2]
  have hdisj : Disjoint (slice false) (slice true) :=
    disjoint_left.mpr fun x h1 h2 ↦ by
      rw [mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
  have hunion : slice false ∪ slice true = H := by
    ext x
    simp only [slice, mem_union, mem_filter]
    cases x (Fin.last m) <;> simp
  have hsum : #(proj false) + #(proj true) = #H := by
    rw [hcard_proj false, hcard_proj true, ← card_union_of_disjoint hdisj, hunion]
  have hle_f := subcubeHittingNumber_le_of_isSubcubeHittingSet (hhit false)
  have hle_t := subcubeHittingNumber_le_of_isSubcubeHittingSet (hhit true)
  omega

/-- Monotonicity of $\gamma_d(m)$ in $m$: $\gamma_d(m) \le \gamma_d(m + 1)$
(`chain_covers.tex:552`). -/
theorem subcubeHittingDensity_le_succ (m d : ℕ) :
    subcubeHittingDensity m d ≤ subcubeHittingDensity (m + 1) d := by
  rw [subcubeHittingDensity_def, subcubeHittingDensity_def, pow_succ]
  have hcast : (2 : ℝ) * (subcubeHittingNumber m d : ℝ) ≤ (subcubeHittingNumber (m + 1) d : ℝ) := by
    exact_mod_cast two_mul_subcubeHittingNumber_le_succ m d
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

theorem monotone_subcubeHittingDensity (d : ℕ) :
    Monotone fun m : ℕ ↦ subcubeHittingDensity m d :=
  monotone_nat_of_le_succ fun m ↦ subcubeHittingDensity_le_succ m d

/-- The asymptotic subcube hitting density $\gamma_d = \sup_{m \ge d} \gamma_d(m) =
\lim_{m \to \infty} \gamma_d(m)$ (`chain_covers.tex:201, 550`). -/
noncomputable def subcubeHittingLimit (d : ℕ) : ℝ :=
  ⨆ m ≥ d, subcubeHittingDensity m d

lemma subcubeHittingLimit_def (d : ℕ) :
    subcubeHittingLimit d = ⨆ m ≥ d, subcubeHittingDensity m d := by
  rfl

private lemma subcubeHittingLimit_eq_ciSup (d : ℕ) :
    subcubeHittingLimit d = ⨆ m : ℕ, subcubeHittingDensity m d := by
  rw [subcubeHittingLimit_def]
  congr 1
  funext m
  by_cases hm : d ≤ m
  · exact ciSup_pos hm
  · rw [ciSup_neg hm, subcubeHittingDensity_eq_zero_of_lt (by omega)]
    exact Real.sSup_empty

/-- Existence of the limit $\gamma_d = \lim_{m \to \infty} \gamma_d(m)$
(`chain_covers.tex:550-552`). -/
theorem tendsto_subcubeHittingDensity (d : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ subcubeHittingDensity m d)
      Filter.atTop (𝓝 (subcubeHittingLimit d)) := by
  rw [subcubeHittingLimit_eq_ciSup]
  exact tendsto_atTop_ciSup (monotone_subcubeHittingDensity d)
    ⟨1, by rintro _ ⟨m, rfl⟩; exact subcubeHittingDensity_le_one m d⟩

/-- **Modulo-$(d + 1)$ layer upper bound** (`chain_covers.tex:557-559`):
$\gamma_d(m) \le \frac{1}{d + 1}$ for all $m, d \in \mathbb{N}$. -/
theorem subcubeHittingDensity_le_inv_succ (m d : ℕ) :
    subcubeHittingDensity m d ≤ 1 / ((d + 1 : ℕ) : ℝ) := by
  let layer (r : Fin (d + 1)) : Finset (Fin m → Bool) :=
    univ.filter fun x ↦ hammingWeight x % (d + 1) = r.1
  have hhit : ∀ r : Fin (d + 1), IsSubcubeHittingSet m d (layer r) := by
    intro r c hc
    let σ := (Subcube.isFiniteDim_of_finite c).freeFinset
    have hσ_card : #σ = d := (Subcube.isFiniteDim_of_finite c).card_freeFinset.trans hc
    let w := hammingWeight c.lowerVertex
    let k := (r.1 + (d + 1) - w % (d + 1)) % (d + 1)
    have hk_le : k ≤ #σ := by
      rw [hσ_card]
      have : k < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
      omega
    obtain ⟨τ, hτσ, hτcard⟩ := exists_subset_card_eq hk_le
    let x : Fin m → Bool := fun i ↦ if i ∈ τ then true else c.lowerVertex i
    have hx_verts : x ∈ c.verts := by
      rw [← Subcube.ofVertexFinset_lowerVertex_freeFinset (Subcube.isFiniteDim_of_finite c),
        Subcube.mem_verts_ofVertexFinset_iff]
      intro i hi
      have hni : i ∉ τ := fun h ↦ hi (hτσ h)
      simp [x, hni]
    have hlow_false : ∀ i ∈ τ, c.lowerVertex i = false := by
      intro i hi
      have hiσ : c i = none :=
        (Subcube.mem_freeFinset_iff (Subcube.isFiniteDim_of_finite c)).mp (hτσ hi)
      simp [Subcube.lowerVertex_apply, hiσ]
    have hwt : hammingWeight x = w + k := by
      rw [hammingWeight_def, ← hτcard]
      have hdisj : Disjoint (univ.filter fun i : Fin m ↦ c.lowerVertex i = true) τ :=
        disjoint_left.mpr fun i h1 h2 ↦ by
          rw [mem_filter] at h1
          have := hlow_false i h2
          rw [h1.2] at this
          cases this
      have hunion : (univ.filter fun i : Fin m ↦ x i = true) =
          (univ.filter fun i : Fin m ↦ c.lowerVertex i = true) ∪ τ := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_union, x]
        by_cases hi : i ∈ τ <;> simp [hi]
      rw [hunion, card_union_of_disjoint hdisj]
      dsimp only [w]
      rw [hammingWeight_def]
    have hmod : hammingWeight x % (d + 1) = r.1 := by
      rw [hwt]
      have hr : r.1 < d + 1 := r.isLt
      have hw : w % (d + 1) < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
      have h1 : (w + k) % (d + 1) =
          (w % (d + 1) + (r.1 + (d + 1) - w % (d + 1))) % (d + 1) := by
        dsimp only [k]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        simp [Nat.add_mod]
      rw [h1, show w % (d + 1) + (r.1 + (d + 1) - w % (d + 1)) = r.1 + (d + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hmod⟩, hx_verts⟩
  have hsum_layers : ∑ r : Fin (d + 1), #(layer r) = 2 ^ m := by
    have hpart : (univ : Finset (Fin m → Bool)) = (univ : Finset (Fin (d + 1))).biUnion layer := by
      ext x
      simp only [mem_univ, mem_biUnion, layer, mem_filter, true_and, true_iff]
      exact ⟨⟨hammingWeight x % (d + 1), Nat.mod_lt _ (Nat.succ_pos d)⟩, rfl⟩
    rw [← card_biUnion]
    · rw [← hpart, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    · intro r₁ _ r₂ _ hne
      refine disjoint_left.mpr fun x h1 h2 ↦ ?_
      simp only [layer, mem_filter] at h1 h2
      exact hne (Fin.ext (h1.2.symm.trans h2.2))
  have hle : (d + 1) * subcubeHittingNumber m d ≤ 2 ^ m := by
    calc
      (d + 1) * subcubeHittingNumber m d
          = ∑ _r : Fin (d + 1), subcubeHittingNumber m d := by simp
      _ ≤ ∑ r : Fin (d + 1), #(layer r) :=
            sum_le_sum fun r _ ↦ subcubeHittingNumber_le_of_isSubcubeHittingSet (hhit r)
      _ = 2 ^ m := hsum_layers
  rw [subcubeHittingDensity_def, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast hle

/-- Upper bound $\gamma_d \le \frac{1}{d + 1}$ (`chain_covers.tex:557`). -/
theorem subcubeHittingLimit_le_inv_succ (d : ℕ) :
    subcubeHittingLimit d ≤ 1 / ((d + 1 : ℕ) : ℝ) :=
  le_of_tendsto (tendsto_subcubeHittingDensity d)
    (Filter.Eventually.of_forall fun m ↦ subcubeHittingDensity_le_inv_succ m d)

/-- Exact density $\gamma_1(m) = 1 / 2$ for all $m \ge 1$ (`chain_covers.tex:214`). -/
theorem subcubeHittingDensity_one {m : ℕ} (hm : 1 ≤ m) :
    subcubeHittingDensity m 1 = 1 / 2 := by
  apply le_antisymm
  · simpa using subcubeHittingDensity_le_inv_succ m 1
  · rw [subcubeHittingDensity_def, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hnat : 2 ^ m ≤ subcubeHittingNumber m 1 * 2 := by
      rcases exists_isSubcubeHittingSet_card_eq_subcubeHittingNumber m 1 with ⟨H, hH, hcard⟩
      rw [← hcard]
      let i₀ : Fin m := ⟨0, hm⟩
      let S₀ := (univ : Finset (Fin m → Bool)).filter fun x ↦ x i₀ = false
      have hcard_S₀ : 2 * #S₀ = 2 ^ m := by
        let flip : (Fin m → Bool) → (Fin m → Bool) := fun x i ↦ if i = i₀ then !x i else x i
        have hflip_inv : Function.Involutive flip := fun x ↦ funext fun i ↦ by
          by_cases hi : i = i₀ <;> simp [flip, hi]
        let S₁ := (univ : Finset (Fin m → Bool)).filter fun x ↦ x i₀ = true
        have hcard_eq : #S₀ = #S₁ :=
          card_bij (fun x _ ↦ flip x)
            (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by simp [flip, (mem_filter.mp hx).2]⟩)
            (fun _ _ _ _ h ↦ hflip_inv.injective h)
            (fun y hy ↦ ⟨flip y,
              mem_filter.mpr ⟨mem_univ _, by simp [flip, (mem_filter.mp hy).2]⟩, hflip_inv y⟩)
        have hdisj : Disjoint S₀ S₁ :=
          disjoint_left.mpr fun x h1 h2 ↦ by
            rw [mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        have hunion : S₀ ∪ S₁ = univ := by
          ext x; simp only [S₀, S₁, mem_union, mem_filter, mem_univ, true_and, iff_true]
          cases x i₀ <;> simp
        have htot : #S₀ + #S₁ = 2 ^ m := by
          rw [← card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
        omega
      have hle_S₀ : #S₀ ≤ #H := by
        refine card_le_card_of_injOn (fun x ↦ if x ∈ H then x else Function.update x i₀ true)
          (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
        · rw [mem_coe] at hx ⊢
          by_cases hxH : x ∈ H
          · simp [hxH]
          · simp only [hxH, ↓reduceIte]
            let c := Subcube.ofVertexFinset x {i₀}
            have hdim : c.dim = 1 := by simp [c]
            rcases hH c hdim with ⟨y, hyH, hyv⟩
            rw [Subcube.mem_verts_ofVertexFinset_iff] at hyv
            have hy_eq : y = Function.update x i₀ true := by
              funext i
              by_cases hi : i = i₀
              · subst hi
                rw [Function.update_self]
                by_contra hnt
                have hyf : y i₀ = false := Bool.eq_false_iff.mpr hnt
                have hxy : y = x := funext fun j ↦ by
                  by_cases hj : j = i₀
                  · subst hj; rw [hyf, (mem_filter.mp hx).2]
                  · exact hyv j (by simp [hj])
                exact hxH (hxy ▸ hyH)
              · rw [Function.update_of_ne hi]
                exact hyv i (by simp [hi])
            exact hy_eq ▸ hyH
        · rw [mem_coe, mem_filter] at hx₁ hx₂
          funext i
          by_cases hi : i = i₀
          · subst hi; rw [hx₁.2, hx₂.2]
          · have hi_eq := congrFun heq i
            dsimp only at hi_eq
            split_ifs at hi_eq with h1 h2
            · exact hi_eq
            · simpa [Function.update_of_ne hi] using hi_eq
            · simpa [Function.update_of_ne hi] using hi_eq
            · simpa [Function.update_of_ne hi] using hi_eq
      omega
    exact_mod_cast hnat

/-- Exact limit constant $\gamma_1 = 1 / 2$ (`chain_covers.tex:214`). -/
theorem subcubeHittingLimit_one : subcubeHittingLimit 1 = 1 / 2 :=
  tendsto_nhds_unique (tendsto_subcubeHittingDensity 1)
    ((tendsto_const_nhds (x := (1 / 2 : ℝ))).congr'
      (Filter.eventually_atTop.mpr ⟨1, fun _ hm ↦ (subcubeHittingDensity_one hm).symm⟩))

/-! ### 2. Lower bound of Theorem 1.5 (Equation (1)) -/

private def adjacentPairSwapFun (n : ℕ) (x : Fin (n / 2) → Bool) (i : Fin n) : Fin n :=
  if h : i.1 / 2 < n / 2 then
    if x ⟨i.1 / 2, h⟩ then
      if hm : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
    else i
  else i

private lemma adjacentPairSwapFun_involutive (n : ℕ) (x : Fin (n / 2) → Bool) :
    Function.Involutive (adjacentPairSwapFun n x) := by
  intro i
  unfold adjacentPairSwapFun
  by_cases h1 : i.1 / 2 < n / 2
  · rw [dite_eq_left h1]
    by_cases h2 : x ⟨i.1 / 2, h1⟩ = true
    · rw [ite_eq_left h2]
      by_cases h3 : i.1 % 2 = 0
      · rw [dite_eq_left h3]
        have hd : (i.1 + 1) / 2 = i.1 / 2 := by omega
        have hm : ¬ (i.1 + 1) % 2 = 0 := by omega
        have h1' : (i.1 + 1) / 2 < n / 2 := hd ▸ h1
        have h2' : x ⟨(i.1 + 1) / 2, h1'⟩ = true := by
          have : (⟨(i.1 + 1) / 2, h1'⟩ : Fin (n / 2)) = ⟨i.1 / 2, h1⟩ := Fin.ext hd
          rw [this]; exact h2
        rw [dite_eq_left h1', ite_eq_left h2', dite_eq_right hm]
        exact Fin.ext (by dsimp)
      · rw [dite_eq_right h3]
        have hd : (i.1 - 1) / 2 = i.1 / 2 := by omega
        have hm : (i.1 - 1) % 2 = 0 := by omega
        have h1' : (i.1 - 1) / 2 < n / 2 := hd ▸ h1
        have h2' : x ⟨(i.1 - 1) / 2, h1'⟩ = true := by
          have : (⟨(i.1 - 1) / 2, h1'⟩ : Fin (n / 2)) = ⟨i.1 / 2, h1⟩ := Fin.ext hd
          rw [this]; exact h2
        rw [dite_eq_left h1', ite_eq_left h2', dite_eq_left hm]
        exact Fin.ext (by dsimp; omega)
    · rw [ite_eq_right h2, dite_eq_left h1, ite_eq_right h2]
  · rw [dite_eq_right h1, dite_eq_right h1]

/-- The product of disjoint adjacent transpositions $(2k, 2k + 1)$ over those
$k < \lfloor n/2 \rfloor$ with $x(k) = \mathrm{true}$ (`chain_covers.tex:580-583`). -/
def adjacentPairSwapPerm (n : ℕ) (x : Fin (n / 2) → Bool) : Equiv.Perm (Fin n) :=
  (adjacentPairSwapFun_involutive n x).toPerm (adjacentPairSwapFun n x)

private lemma adjacentPairSwapPerm_apply (n : ℕ) (x : Fin (n / 2) → Bool) (i : Fin n) :
    adjacentPairSwapPerm n x i = adjacentPairSwapFun n x i := by
  rfl

private lemma adjacentPairSwapPerm_mul (n : ℕ) (x y : Fin (n / 2) → Bool) :
    adjacentPairSwapPerm n x * adjacentPairSwapPerm n y =
      adjacentPairSwapPerm n (fun k ↦ xor (x k) (y k)) := by
  ext i
  rw [Equiv.Perm.mul_apply, adjacentPairSwapPerm_apply, adjacentPairSwapPerm_apply,
    adjacentPairSwapPerm_apply]
  unfold adjacentPairSwapFun
  by_cases h1 : i.1 / 2 < n / 2
  · rw [dite_eq_left h1, dite_eq_left h1]
    cases hx : x ⟨i.1 / 2, h1⟩ <;> cases hy : y ⟨i.1 / 2, h1⟩
    · simp [h1, hx, hy]
    · by_cases hm : i.1 % 2 = 0
      · have hd : (i.1 + 1) / 2 = i.1 / 2 := by omega
        have h1' : (i.1 + 1) / 2 < n / 2 := hd ▸ h1
        have hx' : x ⟨(i.1 + 1) / 2, h1'⟩ = false := by
          have : (⟨(i.1 + 1) / 2, h1'⟩ : Fin (n / 2)) = ⟨i.1 / 2, h1⟩ := Fin.ext hd
          rw [this]; exact hx
        simp [hm, h1', hx', hx, hy]
      · have hd : (i.1 - 1) / 2 = i.1 / 2 := by omega
        have h1' : (i.1 - 1) / 2 < n / 2 := hd ▸ h1
        have hx' : x ⟨(i.1 - 1) / 2, h1'⟩ = false := by
          have : (⟨(i.1 - 1) / 2, h1'⟩ : Fin (n / 2)) = ⟨i.1 / 2, h1⟩ := Fin.ext hd
          rw [this]; exact hx
        simp [hm, h1', hx', hx, hy]
    · simp [h1, hx, hy]
    · by_cases hm : i.1 % 2 = 0
      · have hd : (i.1 + 1) / 2 = i.1 / 2 := by omega
        have hm' : ¬ (i.1 + 1) % 2 = 0 := by omega
        have h1' : (i.1 + 1) / 2 < n / 2 := hd ▸ h1
        have hx' : x ⟨(i.1 + 1) / 2, h1'⟩ = true := by
          have : (⟨(i.1 + 1) / 2, h1'⟩ : Fin (n / 2)) = ⟨i.1 / 2, h1⟩ := Fin.ext hd
          rw [this]; exact hx
        simp only [hm, ↓reduceDIte, ↓reduceIte, h1', hx', hm', hx, hy, Bool.xor_self,
          Bool.false_eq_true]
        omega
      · have hd : (i.1 - 1) / 2 = i.1 / 2 := by omega
        have hm' : (i.1 - 1) % 2 = 0 := by omega
        have h1' : (i.1 - 1) / 2 < n / 2 := hd ▸ h1
        have hx' : x ⟨(i.1 - 1) / 2, h1'⟩ = true := by
          have : (⟨(i.1 - 1) / 2, h1'⟩ : Fin (n / 2)) = ⟨i.1 / 2, h1⟩ := Fin.ext hd
          rw [this]; exact hx
        simp only [hm, ↓reduceDIte, ↓reduceIte, h1', hx', hm', hx, hy, Bool.xor_self,
          Bool.false_eq_true]
        omega
  · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h1]

/-- The map $x \mapsto \mathrm{adjacentPairSwapPerm}\, n\, x$ is injective on
$Q_{\lfloor n/2 \rfloor}$. -/
theorem adjacentPairSwapPerm_injective (n : ℕ) :
    Function.Injective (adjacentPairSwapPerm n) := by
  intro x y h
  funext k
  have hk2 : 2 * k.1 < n := by omega
  have hval := congrArg (fun π : Equiv.Perm (Fin n) ↦ (π ⟨2 * k.1, hk2⟩).1) h
  rw [adjacentPairSwapPerm_apply, adjacentPairSwapPerm_apply] at hval
  unfold adjacentPairSwapFun at hval
  have hdiv : 2 * k.1 / 2 = k.1 := by omega
  have hlt : 2 * k.1 / 2 < n / 2 := by omega
  have hmod : 2 * k.1 % 2 = 0 := by omega
  have hfin : (⟨2 * k.1 / 2, hlt⟩ : Fin (n / 2)) = k := Fin.ext hdiv
  simp only [hlt, ↓reduceDIte, hfin, hmod] at hval
  cases hx : x k <;> cases hy : y k
  · rfl
  · simp [hx, hy] at hval
  · simp [hx, hy] at hval
  · rfl

theorem mul_adjacentPairSwapPerm_injective {n : ℕ} (π₀ : Equiv.Perm (Fin n)) :
    Function.Injective fun x : Fin (n / 2) → Bool ↦ π₀ * adjacentPairSwapPerm n x :=
  (mul_right_injective π₀).comp (adjacentPairSwapPerm_injective n)

/-- Every orbit $Q(\pi_0) = \{\pi_0 \cdot \mathrm{adjacentPairSwapPerm}\, n\, x\}$ of a permutation
chain cover of $(n - d - 1)$-chains induces a $d$-subcube hitting set in $Q_{\lfloor n/2 \rfloor}$
(`chain_covers.tex:585-594`). -/
theorem isSubcubeHittingSet_orbit_of_isPermChainCover {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ n)
    {ℱ : Finset (Equiv.Perm (Fin n))} (hℱ : IsPermChainCover n (n - d - 1) ℱ)
    (π₀ : Equiv.Perm (Fin n)) :
    IsSubcubeHittingSet (n / 2) d
      (univ.filter fun x : Fin (n / 2) → Bool ↦ π₀ * adjacentPairSwapPerm n x ∈ ℱ) := by
  intro c hc
  let x₀ := c.lowerVertex
  let I := (Subcube.isFiniteDim_of_finite c).freeFinset
  have hI_card : #I = d := (Subcube.isFiniteDim_of_finite c).card_freeFinset.trans hc
  let π₁ := π₀ * adjacentPairSwapPerm n x₀
  let removed : Finset ℕ := I.image fun k : Fin (n / 2) ↦ 2 * k.1 + 1
  let S : Finset ℕ := Icc 1 (n - 1) \ removed
  have hrem_sub : removed ⊆ Icc 1 (n - 1) := by
    intro s hs
    rcases mem_image.mp hs with ⟨k, _, rfl⟩
    have hk := k.isLt
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hS_card : #S = n - d - 1 := by
    rw [card_sdiff, inter_eq_left.mpr hrem_sub, Nat.card_Icc,
      card_image_of_injective _ (fun a b h ↦ Fin.ext (by omega)), hI_card]
    omega
  let D : Finset (Finset (Fin n)) := S.image (initialSegmentOfPerm π₁)
  have hD_sub : D ⊆ maximalChainOfPerm π₁ := by
    intro A hA
    rcases mem_image.mp hA with ⟨s, hs, rfl⟩
    have hsle : s ≤ n := by
      have := (mem_Icc.mp (mem_sdiff.mp hs).1).2; omega
    exact initialSegmentOfPerm_mem_maximalChainOfPerm π₁ hsle
  have hD_mem : D ∈ strictChains n (n - d - 1) := by
    rw [mem_strictChains_iff]
    refine ⟨(isBooleanChain_maximalChainOfPerm π₁).subset hD_sub, ?_⟩
    rw [← hS_card]
    refine Finset.card_image_of_injOn fun s₁ hs₁ s₂ hs₂ h ↦ ?_
    rw [mem_coe, mem_sdiff, mem_Icc] at hs₁ hs₂
    have hcard := congrArg Finset.card h
    rw [card_initialSegmentOfPerm π₁ (by omega), card_initialSegmentOfPerm π₁ (by omega)] at hcard
    exact hcard
  rcases (isPermChainCover_iff.mp hℱ) D hD_mem with ⟨π, hπℱ, hcov⟩
  let τ : Equiv.Perm (Fin n) := π₁⁻¹ * π
  have hτ_seg : ∀ s : ℕ, (s = 0 ∨ s = n ∨ s ∈ S) →
      ∀ i : Fin n, i.1 < s ↔ (τ i).1 < s := by
    intro s hs i
    have heq : initialSegmentOfPerm τ s = initialSegmentOfPerm 1 s := by
      rcases hs with rfl | rfl | hsS
      · simp
      · simp
      · have hA : initialSegmentOfPerm π₁ s ∈ D := mem_image_of_mem _ hsS
        have hπ_eq := (chainCovers_maximalChainOfPerm_iff.mp hcov) _ hA
        have hsle : s ≤ n := by have := (mem_Icc.mp (mem_sdiff.mp hsS).1).2; omega
        rw [card_initialSegmentOfPerm π₁ hsle] at hπ_eq
        have hmul : initialSegmentOfPerm (π₁⁻¹ * π) s =
            (initialSegmentOfPerm π s).map π₁⁻¹.toEmbedding := initialSegmentOfPerm_mul π₁⁻¹ π s
        rw [hπ_eq] at hmul
        have h1 : initialSegmentOfPerm (π₁⁻¹ * π₁) s =
            (initialSegmentOfPerm π₁ s).map π₁⁻¹.toEmbedding := initialSegmentOfPerm_mul π₁⁻¹ π₁ s
        rw [inv_mul_cancel] at h1
        exact hmul.trans h1.symm
    have hmem : (τ i ∈ initialSegmentOfPerm τ s) ↔ (τ i ∈ initialSegmentOfPerm 1 s) := by
      rw [heq]
    simpa [mem_initialSegmentOfPerm_iff, Equiv.Perm.one_def] using hmem
  have hτ_even_seg : ∀ k : ℕ, 2 * k ≤ n → (2 * k = 0 ∨ 2 * k = n ∨ 2 * k ∈ S) := by
    intro k hk
    by_cases h0 : k = 0
    · exact Or.inl (by omega)
    · by_cases hn' : 2 * k = n
      · exact Or.inr (Or.inl hn')
      · refine Or.inr (Or.inr (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩))
        intro hmem
        rcases mem_image.mp hmem with ⟨j, _, hj⟩
        omega
  have hτ_pair : ∀ k : Fin (n / 2), (τ ⟨2 * k.1, by omega⟩).1 / 2 = k.1 ∧
      (τ ⟨2 * k.1 + 1, by omega⟩).1 / 2 = k.1 := by
    intro k
    have hlow := hτ_seg (2 * k.1) (hτ_even_seg k.1 (by omega))
    have hhigh := hτ_seg (2 * (k.1 + 1)) (hτ_even_seg (k.1 + 1) (by omega))
    have h1 := (hlow ⟨2 * k.1, by omega⟩).not
    have h2 := (hhigh ⟨2 * k.1, by omega⟩).mp (by dsimp; omega)
    have h3 := (hlow ⟨2 * k.1 + 1, by omega⟩).not
    have h4 := (hhigh ⟨2 * k.1 + 1, by omega⟩).mp (by dsimp; omega)
    dsimp at h1 h2 h3 h4
    omega
  have hτ_fix_notI : ∀ k : Fin (n / 2), k ∉ I →
      τ ⟨2 * k.1, by omega⟩ = ⟨2 * k.1, by omega⟩ ∧
        τ ⟨2 * k.1 + 1, by omega⟩ = ⟨2 * k.1 + 1, by omega⟩ := by
    intro k hkI
    have hmid_mem : 2 * k.1 + 1 ∈ S := by
      refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro hmem
      rcases mem_image.mp hmem with ⟨j, hjI, hj⟩
      have hjk : j = k := Fin.ext (by omega)
      exact hkI (hjk ▸ hjI)
    have hmid := hτ_seg (2 * k.1 + 1) (Or.inr (Or.inr hmid_mem))
    have hp := hτ_pair k
    have h1 : (τ ⟨2 * k.1, by omega⟩).1 < 2 * k.1 + 1 :=
      (hmid ⟨2 * k.1, by omega⟩).mp (by dsimp; omega)
    have h2 : ¬ (τ ⟨2 * k.1 + 1, by omega⟩).1 < 2 * k.1 + 1 :=
      (hmid ⟨2 * k.1 + 1, by omega⟩).not.mp (by dsimp; omega)
    exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
  let z : Fin (n / 2) → Bool := fun k ↦ decide ((τ ⟨2 * k.1, by omega⟩).1 = 2 * k.1 + 1)
  have hτ_eq : τ = adjacentPairSwapPerm n z := by
    ext i
    rw [adjacentPairSwapPerm_apply]
    unfold adjacentPairSwapFun
    by_cases h1 : i.1 / 2 < n / 2
    · let k : Fin (n / 2) := ⟨i.1 / 2, h1⟩
      have hp := hτ_pair k
      rw [dite_eq_left h1]
      change (τ i).1 = (if z k = true then
        if hm : i.1 % 2 = 0 then ⟨i.1 + 1, by omega⟩ else ⟨i.1 - 1, by omega⟩ else i).1
      by_cases hm : i.1 % 2 = 0
      · have hi0 : i = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        have hτi : (τ i).1 = (τ ⟨2 * k.1, by omega⟩).1 := congrArg (fun a ↦ (τ a).1) hi0
        by_cases hsw : (τ ⟨2 * k.1, by omega⟩).1 = 2 * k.1 + 1
        · have hzk : z k = true := decide_eq_true hsw
          rw [ite_eq_left hzk, dite_eq_left hm]
          dsimp [k] at hτi hsw ⊢; omega
        · have hzk : z k = false := decide_eq_false hsw
          rw [ite_eq_right (by simp [hzk])]
          dsimp [k] at hτi hp hsw ⊢; omega
      · have hi1 : i = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        have hτi : (τ i).1 = (τ ⟨2 * k.1 + 1, by omega⟩).1 := congrArg (fun a ↦ (τ a).1) hi1
        have hne : τ ⟨2 * k.1, by omega⟩ ≠ τ ⟨2 * k.1 + 1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val (τ.injective h); dsimp at this; omega
        have hne' : (τ ⟨2 * k.1, by omega⟩).1 ≠ (τ ⟨2 * k.1 + 1, by omega⟩).1 := fun h ↦
          hne (Fin.ext h)
        by_cases hsw : (τ ⟨2 * k.1, by omega⟩).1 = 2 * k.1 + 1
        · have hzk : z k = true := decide_eq_true hsw
          rw [ite_eq_left hzk, dite_eq_right hm]
          dsimp [k] at hτi hp hsw hne' ⊢; omega
        · have hzk : z k = false := decide_eq_false hsw
          rw [ite_eq_right (by simp [hzk])]
          dsimp [k] at hτi hp hsw hne' ⊢; omega
    · rw [dite_eq_right h1]
      have hi_last : i.1 = 2 * (n / 2) := by have := i.isLt; omega
      have hlow : ¬ (τ i).1 < 2 * (n / 2) :=
        (hτ_seg (2 * (n / 2)) (hτ_even_seg (n / 2) (by omega)) i).not.mp (by omega)
      have hlt := (τ i).isLt
      omega
  let y : Fin (n / 2) → Bool := fun k ↦ xor (x₀ k) (z k)
  have hy_verts : y ∈ c.verts := by
    rw [← Subcube.ofVertexFinset_lowerVertex_freeFinset (Subcube.isFiniteDim_of_finite c),
      Subcube.mem_verts_ofVertexFinset_iff]
    intro k hkI
    have hfix := (hτ_fix_notI k hkI).1
    have hzk : z k = false := by
      dsimp only [z]
      rw [hfix]
      simp
    simp [y, hzk, x₀]
  have hπ_eq : π₀ * adjacentPairSwapPerm n y = π := by
    calc
      π₀ * adjacentPairSwapPerm n y
          = π₀ * (adjacentPairSwapPerm n x₀ * adjacentPairSwapPerm n z) := by
            rw [adjacentPairSwapPerm_mul]
      _ = π₁ * τ := by rw [← hτ_eq, mul_assoc]
      _ = π := by simp [τ]
  exact ⟨y, mem_filter.mpr ⟨mem_univ _, hπ_eq.symm ▸ hπℱ⟩, hy_verts⟩

/-- **Lower bound of Theorem 1.5 — Equation (1)** (`chain_covers.tex:596-601`):
For $d \ge 1$ and $2d + 1 \le n$,
$\gamma_d(\lfloor n / 2 \rfloor) \cdot n! \le N(n, n - d - 1)$. -/
theorem chainCoverNumber_near_maximal_lower_bound {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 1 ≤ n) :
    subcubeHittingDensity (n / 2) d * (n.factorial : ℝ) ≤
      (chainCoverNumber n (n - d - 1) : ℝ) := by
  rcases exists_isPermChainCover_card_eq_chainCoverNumber n (n - d - 1) with ⟨ℱ, hℱ, hcard⟩
  have hnat : n.factorial * subcubeHittingNumber (n / 2) d ≤ 2 ^ (n / 2) * #ℱ := by
    have hsum_le : n.factorial * subcubeHittingNumber (n / 2) d ≤
        ∑ π₀ : Equiv.Perm (Fin n),
          #(univ.filter fun x : Fin (n / 2) → Bool ↦ π₀ * adjacentPairSwapPerm n x ∈ ℱ) := by
      calc
        n.factorial * subcubeHittingNumber (n / 2) d
            = ∑ _π₀ : Equiv.Perm (Fin n), subcubeHittingNumber (n / 2) d := by
              simp [Fintype.card_perm, Fintype.card_fin]
        _ ≤ ∑ π₀ : Equiv.Perm (Fin n),
              #(univ.filter fun x : Fin (n / 2) → Bool ↦ π₀ * adjacentPairSwapPerm n x ∈ ℱ) :=
              sum_le_sum fun π₀ _ ↦ subcubeHittingNumber_le_of_isSubcubeHittingSet
                (isSubcubeHittingSet_orbit_of_isPermChainCover hd hn hℱ π₀)
    have hswap :
        (∑ π₀ : Equiv.Perm (Fin n),
          #(univ.filter fun x : Fin (n / 2) → Bool ↦ π₀ * adjacentPairSwapPerm n x ∈ ℱ)) =
        ∑ x : Fin (n / 2) → Bool,
          #(univ.filter fun π₀ : Equiv.Perm (Fin n) ↦ π₀ * adjacentPairSwapPerm n x ∈ ℱ) := by
      simp_rw [card_filter]
      exact sum_comm
    have hfiber : ∀ x : Fin (n / 2) → Bool,
        #(univ.filter fun π₀ : Equiv.Perm (Fin n) ↦ π₀ * adjacentPairSwapPerm n x ∈ ℱ) = #ℱ := by
      intro x
      let g := adjacentPairSwapPerm n x
      refine card_bij (fun π₀ _ ↦ π₀ * g)
        (fun π₀ hπ₀ ↦ (mem_filter.mp hπ₀).2)
        (fun _ _ _ _ h ↦ mul_right_cancel h)
        fun π hπ ↦ ⟨π * g⁻¹, mem_filter.mpr ⟨mem_univ _, by simpa [g] using hπ⟩, by simp⟩
    rw [hswap, sum_congr rfl fun x _ ↦ hfiber x, sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, smul_eq_mul] at hsum_le
    exact hsum_le
  rw [← hcard, subcubeHittingDensity_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm]
  have hcast : (n.factorial : ℝ) * (subcubeHittingNumber (n / 2) d : ℝ) ≤
      (2 : ℝ) ^ (n / 2) * (#ℱ : ℝ) := by exact_mod_cast hnat
  linarith

/-! ### 3. Subcube covering property via inverse Lehmer code -/

/-- **Subcube covering property** (`chain_covers.tex:647-700`):
For any $d \le n$ and any $d$-subcube hitting set $H \subseteq Q_n$, the family
$\mathcal{F}(H) = \{\pi \in S_{n+1} : P(\pi) \in H\}$ covers every strict $(n - d)$-chain in
$B_{n+1}$. -/
theorem isPermChainCover_lehmerParityFilter {n d : ℕ} (hdn : d ≤ n)
    {H : Finset (Fin n → Bool)} (hH : IsSubcubeHittingSet n d H) :
    IsPermChainCover (n + 1) (n - d) (lehmerParityFilter H) := by
  rw [isPermChainCover_iff]
  intro C hC
  rcases mem_strictChains_iff.mp hC with ⟨hCchain, hCcard⟩
  let h : ℕ := n - d + 1
  let gap (i : Fin h) : Finset (Fin (n + 1)) :=
    univ.filter fun x : Fin (n + 1) ↦ gapIndexOfChain C x = i.1
  let gapOf (x : Fin (n + 1)) : Fin h :=
    ⟨gapIndexOfChain C x, lt_of_le_of_lt (gapIndexOfChain_le_card C x) (by omega)⟩
  have hmem_gap : ∀ x : Fin (n + 1), x ∈ gap (gapOf x) := fun x ↦
    mem_filter.mpr ⟨mem_univ _, rfl⟩
  have hgap_disj : Pairwise fun i₁ i₂ : Fin h ↦ Disjoint (gap i₁) (gap i₂) := by
    intro i₁ i₂ hne
    refine disjoint_left.mpr fun x h1 h2 ↦ ?_
    simp only [gap, mem_filter] at h1 h2
    exact hne (Fin.ext (h1.2.symm.trans h2.2))
  have hgap_union : (univ : Finset (Fin h)).biUnion gap = univ := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    exact ⟨gapOf x, hmem_gap x⟩
  have hgap_sum : ∑ i : Fin h, #(gap i) = n + 1 := by
    rw [← card_biUnion (fun i₁ _ i₂ _ hne ↦ hgap_disj hne), hgap_union, Finset.card_univ,
      Fintype.card_fin]
  let freeCoords : Finset (Fin n) :=
    univ.filter fun ix : Fin n ↦
      ∃ y : Fin (n + 1), gapIndexOfChain C y = gapIndexOfChain C ix.succ ∧ y < ix.succ
  have hfree_card : d ≤ #freeCoords := by
    let freeAll : Finset (Fin (n + 1)) :=
      univ.filter fun x : Fin (n + 1) ↦
        ∃ y : Fin (n + 1), gapIndexOfChain C y = gapIndexOfChain C x ∧ y < x
    have hcard_eq : #freeCoords = #freeAll := by
      refine card_bij (fun ix _ ↦ ix.succ)
        (fun ix hix ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hix).2⟩)
        (fun _ _ _ _ h' ↦ Fin.succ_injective _ h')
        fun x hx ↦ ?_
      rcases (mem_filter.mp hx).2 with ⟨y, hygap, hylt⟩
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        subst h0; exact not_lt_of_ge (Fin.zero_le y) hylt
      refine ⟨x.pred hx_ne, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.succ_pred x hx_ne⟩
      rw [Fin.succ_pred]
      exact ⟨y, hygap, hylt⟩
    let nonEmptyGaps := (univ : Finset (Fin h)).filter fun i ↦ (gap i).Nonempty
    have hfreeAll_part : freeAll = nonEmptyGaps.biUnion fun i ↦
        (gap i).filter fun x ↦ ∃ y ∈ gap i, y < x := by
      ext x
      simp only [freeAll, nonEmptyGaps, mem_filter, mem_univ, true_and, mem_biUnion, gap]
      constructor
      · rintro ⟨y, hygap, hylt⟩
        exact ⟨gapOf x, ⟨⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, rfl, y, hygap, hylt⟩⟩
      · rintro ⟨i, ⟨_, hxi, y, hygap, hylt⟩⟩
        exact ⟨y, hygap.trans hxi.symm, hylt⟩
    have hgap_nonmin : ∀ i ∈ nonEmptyGaps,
        #((gap i).filter fun x ↦ ∃ y ∈ gap i, y < x) = #(gap i) - 1 := by
      intro i hi
      have hne : (gap i).Nonempty := (mem_filter.mp hi).2
      let mᵢ := (gap i).min' hne
      have hfilt : ((gap i).filter fun x ↦ ∃ y ∈ gap i, y < x) = (gap i).erase mᵢ := by
        ext x
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨hx, y, hy, hylt⟩
          refine ⟨?_, hx⟩
          intro hxm
          subst hxm
          exact not_lt_of_ge (min'_le (gap i) y hy) hylt
        · rintro ⟨hxm, hx⟩
          exact ⟨hx, mᵢ, min'_mem (gap i) hne, lt_of_le_of_ne (min'_le (gap i) x hx) (Ne.symm hxm)⟩
      rw [hfilt, card_erase_of_mem (min'_mem (gap i) hne)]
    have hfreeAll_card : #freeAll = (∑ i ∈ nonEmptyGaps, #(gap i)) - #nonEmptyGaps := by
      rw [hfreeAll_part, card_biUnion]
      · rw [sum_congr rfl hgap_nonmin]
        have hadd : (∑ i ∈ nonEmptyGaps, (#(gap i) - 1)) + #nonEmptyGaps =
            ∑ i ∈ nonEmptyGaps, #(gap i) := by
          have hcard_one : #nonEmptyGaps = ∑ _i ∈ nonEmptyGaps, 1 := by simp
          rw [hcard_one, ← sum_add_distrib]
          refine sum_congr rfl fun i hi ↦ ?_
          have hpos : 1 ≤ #(gap i) := card_pos.mpr (mem_filter.mp hi).2
          omega
        omega
      · intro i₁ _ i₂ _ hne
        exact (hgap_disj hne).mono (filter_subset _ _) (filter_subset _ _)
    have hsum_ne : ∑ i ∈ nonEmptyGaps, #(gap i) = n + 1 := by
      refine (sum_subset (filter_subset _ _) fun i _ hi ↦ ?_).trans hgap_sum
      rw [mem_filter] at hi
      have hemp : gap i = ∅ := not_nonempty_iff_eq_empty.mp fun hne ↦ hi ⟨mem_univ _, hne⟩
      simp [hemp]
    have hcard_ne_le : #nonEmptyGaps ≤ h := by
      exact (card_filter_le _ _).trans (by simp)
    rw [hcard_eq, hfreeAll_card, hsum_ne]
    omega
  let extCount (ix : Fin n) : ℕ :=
    #(univ.filter fun y : Fin (n + 1) ↦
      y < ix.succ ∧ gapIndexOfChain C ix.succ < gapIndexOfChain C y)
  let x₀ : Fin n → Bool := fun ix ↦ decide (extCount ix % 2 = 1)
  obtain ⟨subCoords, hsub_free, hsub_card⟩ := exists_subset_card_eq hfree_card
  let c : Subcube (Fin n) := Subcube.ofVertexFinset x₀ subCoords
  have hc_dim : c.dim = d := by simp [c, hsub_card]
  rcases hH c hc_dim with ⟨v, hvH, hv_verts⟩
  have hv_big : v ∈ (Subcube.ofVertexFinset x₀ freeCoords).verts :=
    (Subcube.le_iff_verts_subset.mp
      (Subcube.ofVertexFinset_le_ofVertexFinset_iff.mpr hsub_free)) hv_verts
  let e (i : Fin h) : Fin #(gap i) ≃o gap i := (gap i).orderIsoOfFin rfl
  let targetCode (i : Fin h) (j : Fin #(gap i)) : Fin (j.1 + 1) :=
    if hj : j.1 = 0 then ⟨0, Nat.succ_pos _⟩
    else
      have hx_ne : ((e i j).1 : Fin (n + 1)) ≠ 0 := by
        have h0_lt : (⟨0, by omega⟩ : Fin #(gap i)) < j := by
          change 0 < j.1; omega
        have hlt : (e i ⟨0, by omega⟩).1 < (e i j).1 := (e i).strictMono h0_lt
        intro h0
        rw [h0] at hlt
        exact not_lt_of_ge (Fin.zero_le _) hlt
      let ix : Fin n := ((e i j).1).pred hx_ne
      if decide (extCount ix % 2 = 1) = v ix then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let τ (i : Fin h) : Equiv.Perm (Fin #(gap i)) := (invLehmerEquiv #(gap i)).symm (targetCode i)
  have hτ_code : ∀ (i : Fin h) (j : Fin #(gap i)), invLehmerCode (τ i) j = (targetCode i j).1 := by
    intro i j
    rw [← invLehmerEquiv_apply_val]
    have h1 := congrFun ((invLehmerEquiv #(gap i)).apply_symm_apply (targetCode i)) j
    exact congrArg Fin.val h1
  let offset (i : Fin h) : ℕ := ∑ i' ∈ univ.filter (fun i' : Fin h ↦ i'.1 < i.1), #(gap i')
  have hoffset_add_le : ∀ i : Fin h, offset i + #(gap i) ≤ n + 1 := by
    intro i
    have hnot : i ∉ univ.filter (fun i' : Fin h ↦ i'.1 < i.1) := by simp
    have hadd : offset i + #(gap i) =
        ∑ i' ∈ insert i (univ.filter fun i' : Fin h ↦ i'.1 < i.1), #(gap i') := by
      rw [sum_insert hnot, add_comm]
    rw [hadd]
    exact (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (le_of_eq hgap_sum)
  have hoffset_mono : ∀ {i₁ i₂ : Fin h}, i₁ < i₂ → offset i₁ + #(gap i₁) ≤ offset i₂ := by
    intro i₁ i₂ hlt
    have hnot : i₁ ∉ univ.filter (fun i' : Fin h ↦ i'.1 < i₁.1) := by simp
    have hadd : offset i₁ + #(gap i₁) =
        ∑ i' ∈ insert i₁ (univ.filter fun i' : Fin h ↦ i'.1 < i₁.1), #(gap i') := by
      rw [sum_insert hnot, add_comm]
    rw [hadd]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
    intro k hk
    rw [mem_insert, mem_filter] at hk
    rw [mem_filter]
    have hlt' : i₁.1 < i₂.1 := hlt
    rcases hk with rfl | ⟨_, hklt⟩
    · exact ⟨mem_univ _, hlt'⟩
    · exact ⟨mem_univ _, lt_trans hklt hlt'⟩
  let pos (x : Fin (n + 1)) : Fin (n + 1) :=
    ⟨offset (gapOf x) + ((τ (gapOf x)).symm ((e (gapOf x)).symm ⟨x, hmem_gap x⟩)).1, by
      have h1 := ((τ (gapOf x)).symm ((e (gapOf x)).symm ⟨x, hmem_gap x⟩)).isLt
      have h2 := hoffset_add_le (gapOf x)
      omega⟩
  have hpos_val : ∀ (i : Fin h) (x : Fin (n + 1)) (hx : x ∈ gap i),
      (pos x).1 = offset i + ((τ i).symm ((e i).symm ⟨x, hx⟩)).1 := by
    intro i x hx
    have hgi : gapOf x = i := Fin.ext (mem_filter.mp hx).2
    subst hgi
    rfl
  have hpos_lt_of_gap_lt : ∀ {x y : Fin (n + 1)}, gapOf x < gapOf y → pos x < pos y := by
    intro x y hlt
    change (pos x).1 < (pos y).1
    have h1 : (pos x).1 < offset (gapOf x) + #(gap (gapOf x)) := by
      dsimp only [pos]
      have := ((τ (gapOf x)).symm ((e (gapOf x)).symm ⟨x, hmem_gap x⟩)).isLt
      omega
    have h2 : offset (gapOf x) + #(gap (gapOf x)) ≤ offset (gapOf y) := hoffset_mono hlt
    have h3 : offset (gapOf y) ≤ (pos y).1 := by dsimp only [pos]; omega
    omega
  have hpos_inj : Function.Injective pos := by
    intro x y hxy
    have hgi : gapOf x = gapOf y := by
      rcases lt_trichotomy (gapOf x) (gapOf y) with hlt | heq | hgt
      · exact False.elim (ne_of_lt (hpos_lt_of_gap_lt hlt) hxy)
      · exact heq
      · exact False.elim (ne_of_gt (hpos_lt_of_gap_lt hgt) hxy)
    let i := gapOf x
    have hx : x ∈ gap i := hmem_gap x
    have hy : y ∈ gap i := by dsimp only [i]; rw [hgi]; exact hmem_gap y
    have hval := congrArg Fin.val hxy
    rw [hpos_val i x hx, hpos_val i y hy] at hval
    have heq_sub : (τ i).symm ((e i).symm ⟨x, hx⟩) = (τ i).symm ((e i).symm ⟨y, hy⟩) :=
      Fin.ext (by omega)
    exact congrArg Subtype.val ((e i).symm.injective ((τ i).symm.injective heq_sub))
  let π : Equiv.Perm (Fin (n + 1)) :=
    (Equiv.ofBijective pos (Finite.injective_iff_bijective.mp hpos_inj)).symm
  have hπ_symm : ∀ x : Fin (n + 1), π.symm x = pos x := fun _ ↦ rfl
  have hπ_cov : ChainCovers (maximalChainOfPerm π) C := by
    rw [hCchain.chainCovers_maximalChainOfPerm_iff_monotone]
    intro p q hpq
    by_contra hlt
    dsimp only [Function.comp_apply] at hlt
    have hgt : gapOf (π q) < gapOf (π p) := by
      change gapIndexOfChain C (π q) < gapIndexOfChain C (π p)
      omega
    have hpos_gt : pos (π q) < pos (π p) := hpos_lt_of_gap_lt hgt
    rw [← hπ_symm, ← hπ_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hpos_gt
    exact not_lt_of_ge hpq hpos_gt
  have hπ_par : lehmerParityVec π = v := by
    funext ix
    let x := ix.succ
    let i := gapOf x
    have hx : x ∈ gap i := hmem_gap x
    let j : Fin #(gap i) := (e i).symm ⟨x, hx⟩
    have heij : (e i j).1 = x := by simp [j]
    have hcode_split : invLehmerCode π x = extCount ix + invLehmerCode (τ i) j := by
      rw [invLehmerCode_def]
      let A := univ.filter fun y : Fin (n + 1) ↦ y < x ∧ π.symm x < π.symm y ∧ gapOf y ≠ i
      let B := univ.filter fun y : Fin (n + 1) ↦ y < x ∧ π.symm x < π.symm y ∧ gapOf y = i
      have hdisj : Disjoint A B :=
        disjoint_left.mpr fun y h1 h2 ↦ by
          simp only [A, B, mem_filter] at h1 h2; exact h1.2.2.2 h2.2.2.2
      have hunion : (univ.filter fun y : Fin (n + 1) ↦ y < x ∧ π.symm x < π.symm y) = A ∪ B := by
        ext y; simp only [A, B, mem_union, mem_filter, mem_univ, true_and]; tauto
      have hA_eq : A = univ.filter fun y : Fin (n + 1) ↦
          y < ix.succ ∧ gapIndexOfChain C ix.succ < gapIndexOfChain C y := by
        ext y
        simp only [A, mem_filter, mem_univ, true_and, hπ_symm, x]
        constructor
        · rintro ⟨hylt, hposlt, hne⟩
          refine ⟨hylt, ?_⟩
          by_contra hge
          have hlt : gapOf y < i := lt_of_le_of_ne
            (by change gapIndexOfChain C y ≤ gapIndexOfChain C ix.succ; omega) hne
          exact not_lt_of_ge (le_of_lt (hpos_lt_of_gap_lt hlt)) hposlt
        · rintro ⟨hylt, hglt⟩
          have hgt : i < gapOf y := hglt
          exact ⟨hylt, hpos_lt_of_gap_lt hgt, ne_of_gt hgt⟩
      have hB_card : #B = invLehmerCode (τ i) j := by
        rw [invLehmerCode_def]
        refine card_bij (fun y hy ↦ (e i).symm ⟨y, (mem_filter.mp hy).2.2.2 ▸ hmem_gap y⟩)
          (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ h' ↦ ?_) fun j' hj' ↦ ?_
        · have hy' := (mem_filter.mp hy).2
          have hyi : y ∈ gap i := hy'.2.2 ▸ hmem_gap y
          refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
          · rw [← (e i).lt_iff_lt, OrderIso.apply_symm_apply]
            change y < (e i j).1
            rw [heij]; exact hy'.1
          · have hplt : (pos x).1 < (pos y).1 := by
              rw [← hπ_symm, ← hπ_symm]; exact hy'.2.1
            rw [hpos_val i x hx, hpos_val i y hyi] at hplt
            change ((τ i).symm j).1 < ((τ i).symm ((e i).symm ⟨y, hyi⟩)).1
            dsimp only [j]
            omega
        · exact congrArg Subtype.val ((e i).symm.injective h')
        · rw [mem_filter] at hj'
          let y : Fin (n + 1) := (e i j').1
          have hyi : y ∈ gap i := (e i j').2
          have hygap : gapOf y = i := Fin.ext (mem_filter.mp hyi).2
          have hylt : y < x := by
            rw [← heij]; exact (e i).strictMono hj'.2.1
          have hposlt : π.symm x < π.symm y := by
            rw [hπ_symm, hπ_symm]
            change (pos x).1 < (pos y).1
            rw [hpos_val i x hx, hpos_val i y hyi]
            have hsub : (e i).symm ⟨y, hyi⟩ = j' := by
              apply (e i).injective; simp [y]
            rw [hsub]
            have hlt' : ((τ i).symm j).1 < ((τ i).symm j').1 := hj'.2.2
            dsimp only [j] at hlt'
            omega
          refine ⟨y, mem_filter.mpr ⟨mem_univ _, hylt, hposlt, hygap⟩, ?_⟩
          apply (e i).injective; simp [y]
      rw [hunion, card_union_of_disjoint hdisj, hA_eq, hB_card]
    rw [lehmerParityVec_apply, hcode_split, hτ_code]
    by_cases hj0 : j.1 = 0
    · have hnotfree : ix ∉ freeCoords := by
        simp only [freeCoords, mem_filter, mem_univ, true_and, not_exists, not_and]
        intro y hygap hylt
        have hyi : y ∈ gap i := mem_filter.mpr ⟨mem_univ _, hygap⟩
        let j' : Fin #(gap i) := (e i).symm ⟨y, hyi⟩
        have hj'lt : j' < j := by
          rw [← (e i).lt_iff_lt]
          change (e i j').1 < (e i j).1
          rw [heij]; simpa [j'] using hylt
        have : j'.1 < j.1 := hj'lt
        omega
      have hvx : v ix = x₀ ix := (Subcube.mem_verts_ofVertexFinset_iff.mp hv_big) ix hnotfree
      simp [targetCode, hj0, hvx, x₀]
    · have hx_ne : ((e i j).1 : Fin (n + 1)) ≠ 0 := by rw [heij]; exact Fin.succ_ne_zero ix
      have hpred : ((e i j).1).pred hx_ne = ix := by
        apply Fin.succ_injective
        rw [Fin.succ_pred, heij]
      have htc : (targetCode i j).1 =
          if decide (extCount ix % 2 = 1) = v ix then 0 else 1 := by
        simp only [targetCode, hj0, ↓reduceDIte, hpred]
        split_ifs <;> rfl
      rw [htc]
      by_cases hpar : decide (extCount ix % 2 = 1) = v ix
      · simp [hpar]
      · simp only [hpar, ↓reduceIte]
        have hmod := Nat.mod_two_eq_zero_or_one (extCount ix)
        cases hv : v ix
        · simp only [hv, decide_eq_false_iff_not, not_not] at hpar
          simp [show (extCount ix + 1) % 2 = 0 by omega]
        · simp only [hv, decide_eq_true_eq] at hpar
          simp [show (extCount ix + 1) % 2 = 1 by omega]
  exact ⟨π, mem_lehmerParityFilter_iff.mpr (hπ_par.symm ▸ hvH), hπ_cov⟩

/-- Quantitative upper bound for $N(n + 1, n - d)$ via inverse Lehmer parity filtering and
coordinate-permutation averaging (`chain_covers.tex:762-777`). -/
theorem chainCoverNumber_near_maximal_upper_bound {n d : ℕ} (hdn : d ≤ n) :
    (chainCoverNumber (n + 1) (n - d) : ℝ) / ((n + 1).factorial : ℝ) ≤
      subcubeHittingDensity n d +
        2 * totalVariationDist (lehmerParityWeightPMF n) (binomialHalfPMF n) := by
  rcases exists_isSubcubeHittingSet_card_eq_subcubeHittingNumber n d with ⟨H, hH, hcard⟩
  rcases exists_coordPerm_lehmerFilter_card_le H with ⟨σ, hσ⟩
  have hHσ : IsSubcubeHittingSet n d (H.image fun x ↦ x ∘ σ) :=
    (isSubcubeHittingSet_image_comp_perm_iff σ H).mpr hH
  have hcov : IsPermChainCover (n + 1) (n - d) (lehmerParityFilter (H.image fun x ↦ x ∘ σ)) :=
    isPermChainCover_lehmerParityFilter hdn hHσ
  have hle : chainCoverNumber (n + 1) (n - d) ≤ #(lehmerParityFilter (H.image fun x ↦ x ∘ σ)) :=
    chainCoverNumber_le_of_isPermChainCover hcov
  calc
    (chainCoverNumber (n + 1) (n - d) : ℝ) / ((n + 1).factorial : ℝ)
        ≤ (#(lehmerParityFilter (H.image fun x ↦ x ∘ σ)) : ℝ) / ((n + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    _ ≤ (#H : ℝ) / (2 : ℝ) ^ n +
          2 * totalVariationDist (lehmerParityWeightPMF n) (binomialHalfPMF n) := hσ
    _ = subcubeHittingDensity n d +
          2 * totalVariationDist (lehmerParityWeightPMF n) (binomialHalfPMF n) := by
          rw [hcard, subcubeHittingDensity_def]

/-! ### 4. Theorem 1.5 -/

/-- **Theorem 1.5** (`\label{thm:near-maximal-gamma}`, `chain_covers.tex:198-206`):
For any fixed $d \ge 1$, if $\gamma = \lim_{m \to \infty} g(m, d) / 2^m$, then
$N(n, n - d - 1) / n! \to \gamma$ as $n \to \infty$. -/
theorem near_maximal_chainCover_tendsto_of_tendsto {d : ℕ} {γ : ℝ} (hd : 1 ≤ d)
    (hγ : Filter.Tendsto (fun m : ℕ ↦ subcubeHittingDensity m d) Filter.atTop (𝓝 γ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (chainCoverNumber n (n - d - 1) : ℝ) / (n.factorial : ℝ))
      Filter.atTop (𝓝 γ) := by
  have hdiv2 : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  have hsub1 : Filter.Tendsto (fun n : ℕ ↦ n - 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ by omega⟩
  have hlow_lim :
      Filter.Tendsto (fun n : ℕ ↦ subcubeHittingDensity (n / 2) d) Filter.atTop (𝓝 γ) :=
    hγ.comp hdiv2
  have hup_lim :
      Filter.Tendsto
        (fun n : ℕ ↦ subcubeHittingDensity (n - 1) d +
          2 * totalVariationDist (lehmerParityWeightPMF (n - 1)) (binomialHalfPMF (n - 1)))
        Filter.atTop (𝓝 γ) := by
    have htv := tendsto_totalVariationDist_lehmerParityWeight_zero.comp hsub1
    simpa using (hγ.comp hsub1).add (htv.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2 * d + 1, fun n hn ↦ ?_⟩
    have h := chainCoverNumber_near_maximal_lower_bound hd hn
    exact (le_div_iff₀ (by positivity)).mpr h
  · refine Filter.eventually_atTop.mpr ⟨d + 1, fun n hn ↦ ?_⟩
    have hn_eq : (n - 1) + 1 = n := by omega
    have h := chainCoverNumber_near_maximal_upper_bound (n := n - 1) (d := d) (by omega)
    rw [hn_eq, Nat.sub_right_comm] at h
    exact h

/-- **Theorem 1.5 (`o(1)` form)** (`chain_covers.tex:205`):
Under the hypotheses of Theorem 1.5, there exists $\varepsilon : \mathbb{N} \to \mathbb{R}$ with
$\varepsilon(n) \to 0$ and $N(n, n - d - 1) = (\gamma + \varepsilon(n)) n!$ for all $n$. -/
theorem near_maximal_chainCover_asymptotic_of_tendsto {d : ℕ} {γ : ℝ} (hd : 1 ≤ d)
    (hγ : Filter.Tendsto (fun m : ℕ ↦ subcubeHittingDensity m d) Filter.atTop (𝓝 γ)) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧
      ∀ n : ℕ, (chainCoverNumber n (n - d - 1) : ℝ) = (γ + ε n) * (n.factorial : ℝ) := by
  refine ⟨fun n ↦ (chainCoverNumber n (n - d - 1) : ℝ) / (n.factorial : ℝ) - γ, ?_, fun n ↦ ?_⟩
  · simpa using (near_maximal_chainCover_tendsto_of_tendsto hd hγ).sub_const γ
  · have hne : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    ring

/-- **Theorem 1.5 (unconditional form)** (`chain_covers.tex:198-206, 550-552`):
For every fixed $d \ge 1$, $N(n, n - d - 1) / n! \to \gamma_d$ as $n \to \infty$. -/
theorem near_maximal_chainCover_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun n : ℕ ↦ (chainCoverNumber n (n - d - 1) : ℝ) / (n.factorial : ℝ))
      Filter.atTop (𝓝 (subcubeHittingLimit d)) :=
  near_maximal_chainCover_tendsto_of_tendsto hd (tendsto_subcubeHittingDensity d)

/-- **Theorem 1.5 ($t = d + 1$ form)** (`chain_covers.tex:207-211`):
For every fixed $t \ge 2$, $N(n, n - t) / n! \to \gamma_{t - 1}$ as $n \to \infty$. -/
theorem near_maximal_chainCover_tendsto_sub_t {t : ℕ} (ht : 2 ≤ t) :
    Filter.Tendsto
      (fun n : ℕ ↦ (chainCoverNumber n (n - t) : ℝ) / (n.factorial : ℝ))
      Filter.atTop (𝓝 (subcubeHittingLimit (t - 1))) := by
  have h := near_maximal_chainCover_tendsto (d := t - 1) (by omega)
  refine h.congr fun n ↦ ?_
  have heq : n - (t - 1) - 1 = n - t := by omega
  rw [heq]

end Papers.arxiv_2606_29385

end
