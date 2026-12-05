module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Hamilton decompositions of
   the directed 5-torus for odd modulus", arXiv:2604.27140, https://arxiv.org/abs/2604.27140v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27140.ScheduleAndReturn

/-!
# Return Criterion, Layer-1 Matching Certificate, Conjugacy, and the $m = 3$ Certificate

This module formalizes Sections 2, 5, and 6, Lemma `lem:m3certificate`, and Appendices A and B of
SangHyun Park, *Hamilton decompositions of the directed 5-torus for odd modulus*
(`arXiv:2604.27140v1`):

1. **Return criterion** (Section 2):
   - Lifting colored layer maps to `torusColorStep` via `unIotaLayer` and `layerMapIter`.
   - Bijectivity of `torusColorStep`, existence of directed 1-factors `isOneFactor_colorDigraph_*`,
     and `return_criterion`: `(colorDigraph m c).HasDirectedHamiltonCycle ↔ IsSingleCycle (R_c)`.
2. **Exact-cover certificate and matching lemma** (Section 5 & Appendix A):
   - Image cells `imageCell`, the 27 feasible zero-sets `feasibleZeroSets`, and the matching
     condition `matchingCondition` (`(MC)`).
   - Symbolic coordinate-class reduction `coordClass` / `symZeroSet` verified by kernel `decide`,
     yielding `exact_cover_appendix`, `exact_cover_certificate`, `matching_table_lemma`, and
     `bijective_normalizedReturnG`.
3. **Conjugacy of $R_c$, $G_c$, and $G$** (Section 6):
   - Closed-form expressions `colorReturnMap_eq_ge5` and `colorReturnMap_eq_three`.
   - Equivalence `isSingleCycle_colorReturnMap_iff_normalizedReturnG` for all odd $m \ge 3$.
4. **The $m = 3$ finite return certificate** (Appendix B & `\label{lem:m3certificate}`):
   - Verbatim transcription of Table 3 (`m3CycleCoords`, `m3CyclePoint`) and kernel `decide`
     verification of `isSingleCycle_normalizedReturnG_three` and `m3_finite_return_certificate`.
-/

public section

namespace Papers.arxiv_2604_27140

open Finset Function

/-! ### Section 2: Return Criterion (`lem:return`, `d5_odd.tex:139-151`) -/

private theorem unIotaLayer_inj {m : ℕ} {t₁ t₂ : ZMod m} {w₁ w₂ : RootFlat m}
    (h : unIotaLayer m t₁ w₁ = unIotaLayer m t₂ w₂) : t₁ = t₂ ∧ w₁ = w₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg (sigmaSum m) h
  · simpa using congrArg (iotaRootFlat m) h

/-- Applying `torusColorStep` on layer $t$ advances the layer by $1$ and applies the colored
layer map $P_{t,c}$ on the root flat (`d5_odd.tex:120-133`). -/
theorem torusColorStep_unIotaLayer (m : ℕ) (c : ZMod 5) (t : ZMod m) (w : RootFlat m) :
    torusColorStep m c (unIotaLayer m t w) = unIotaLayer m (t + 1) (layerMap m t c w) := by
  have hsig : sigmaSum m (torusColorStep m c (unIotaLayer m t w)) = t + 1 := by
    rw [torusColorStep_apply, sigmaSum_add_stdBasis, sigmaSum_unIotaLayer]
  have hiota : iotaRootFlat m (torusColorStep m c (unIotaLayer m t w)) = layerMap m t c w := by
    rw [torusColorStep_apply, iotaRootFlat_add_stdBasis, sigmaSum_unIotaLayer,
      iotaRootFlat_unIotaLayer, layerMap_apply]
  have hrecon := unIotaLayer_sigmaSum_iotaRootFlat m (torusColorStep m c (unIotaLayer m t w))
  rw [hsig, hiota] at hrecon
  exact hrecon.symm

/-- Iterating `torusColorStep` $k$ times from layer $0$ lands on layer $k \pmod m$ with root-flat
coordinate `layerMapIter m c k w` (`d5_odd.tex:134-137`). -/
theorem iterate_torusColorStep_unIotaLayer_zero (m : ℕ) (c : ZMod 5) (k : ℕ) (w : RootFlat m) :
    (torusColorStep m c)^[k] (unIotaLayer m 0 w) =
      unIotaLayer m (k : ZMod m) (layerMapIter m c k w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, torusColorStep_unIotaLayer, layerMapIter_succ,
      Nat.cast_add, Nat.cast_one]

/-- After $m$ steps from layer $0$, `torusColorStep` returns to layer $0$ via the color-$c$ return
map $R_c$ (`d5_odd.tex:134-137, 146-148`). -/
theorem iterate_torusColorStep_m_unIotaLayer_zero (m : ℕ) (c : ZMod 5) (w : RootFlat m) :
    (torusColorStep m c)^[m] (unIotaLayer m 0 w) = unIotaLayer m 0 (colorReturnMap m c w) := by
  rw [iterate_torusColorStep_unIotaLayer_zero, ZMod.natCast_self, colorReturnMap_apply]

/-- If every colored layer map $P_{t,c}$ is bijective, then the color-$c$ torus step map is
bijective (`d5_odd.tex:145-146`). -/
theorem bijective_torusColorStep_of_bijective_layerMap (m : ℕ) (c : ZMod 5)
    (hbij : ∀ t : ZMod m, Function.Bijective (layerMap m t c)) :
    Function.Bijective (torusColorStep m c) := by
  constructor
  · intro x y hxy
    have hx := unIotaLayer_sigmaSum_iotaRootFlat m x
    have hy := unIotaLayer_sigmaSum_iotaRootFlat m y
    rw [← hx, ← hy, torusColorStep_unIotaLayer, torusColorStep_unIotaLayer] at hxy
    obtain ⟨ht, hw⟩ := unIotaLayer_inj hxy
    have hsig : sigmaSum m x = sigmaSum m y := add_right_cancel ht
    rw [hsig] at hw
    have hiota : iotaRootFlat m x = iotaRootFlat m y := (hbij (sigmaSum m y)).1 hw
    rw [← hx, ← hy, hsig, hiota]
  · intro y
    obtain ⟨w, hw⟩ := (hbij (sigmaSum m y - 1)).2 (iotaRootFlat m y)
    refine ⟨unIotaLayer m (sigmaSum m y - 1) w, ?_⟩
    rw [torusColorStep_unIotaLayer, sub_add_cancel, hw, unIotaLayer_sigmaSum_iotaRootFlat]

/-- If every colored layer map $P_{t,c}$ is bijective, then the color-$c$ subdigraph admits a
directed 1-factor realizing `torusColorStep m c` (`d5_odd.tex:145-146, 238-239`). -/
theorem isOneFactor_colorDigraph_of_bijective_layerMap (m : ℕ) (c : ZMod 5)
    (hbij : ∀ t : ZMod m, Function.Bijective (layerMap m t c)) :
    ∃ σ : Equiv.Perm (Vertex m),
      (colorDigraph m c).IsOneFactor σ ∧ ∀ x, σ x = torusColorStep m c x := by
  let σ : Equiv.Perm (Vertex m) :=
    Equiv.ofBijective (torusColorStep m c)
      (bijective_torusColorStep_of_bijective_layerMap m c hbij)
  refine ⟨σ, ?_, fun _ ↦ rfl⟩
  rw [Digraph.isOneFactor_iff]
  intro x
  exact (colorDigraph_adj c x (σ x)).mpr rfl

private theorem bijective_layerMapIter (m : ℕ) (c : ZMod 5)
    (hbij : ∀ t : ZMod m, Function.Bijective (layerMap m t c)) :
    ∀ k : ℕ, Function.Bijective (layerMapIter m c k)
  | 0 => by
    have hfun : layerMapIter m c 0 = id := funext (layerMapIter_zero m c)
    rw [hfun]
    exact Function.bijective_id
  | k + 1 => by
    have hfun : layerMapIter m c (k + 1) = layerMap m (k : ZMod m) c ∘ layerMapIter m c k := by
      funext w
      exact layerMapIter_succ m c k w
    rw [hfun]
    exact (hbij (k : ZMod m)).comp (bijective_layerMapIter m c hbij k)

private theorem card_vertex (m : ℕ) [NeZero m] : Fintype.card (Vertex m) = m ^ 5 := by
  change Fintype.card (ZMod 5 → ZMod m) = m ^ 5
  simp [ZMod.card]

private theorem card_vertex_eq_mul_card_rootFlat (m : ℕ) [NeZero m] :
    Fintype.card (Vertex m) = m * Fintype.card (RootFlat m) := by
  rw [card_vertex, card_rootFlat]
  ring

private theorem zmod_natCast_mul_add_eq {m M N : ℕ} [NeZero M]
    (hN : N = m * M) (k : ZMod M) :
    ((m * k.val : ℕ) : ZMod N) + (m : ZMod N) = ((m * (k + 1).val : ℕ) : ZMod N) := by
  have hklt : k.val < M := ZMod.val_lt k
  by_cases h : k.val + 1 < M
  · have hval : (k + 1).val = k.val + 1 := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < M),
        Nat.mod_eq_of_lt h]
    rw [hval, mul_add, mul_one, Nat.cast_add]
  · have hEq : k.val + 1 = M := by omega
    have hval : (k + 1).val = 0 := by
      by_cases hM1 : M = 1
      · have hlt : (k + 1).val < 1 := hM1 ▸ ZMod.val_lt (k + 1)
        omega
      · have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < M),
          hEq, Nat.mod_self]
    rw [hval, mul_zero, Nat.cast_zero, ← Nat.cast_add, show m * k.val + m = m * (k.val + 1) by ring,
      hEq, ← hN, ZMod.natCast_self]

/-- Lemma `lem:return` (`d5_odd.tex:139-151`): when every layer map $P_{t,c}$ is a bijection,
color class $c$ is a directed Hamilton cycle of $D_5(m)$ if and only if the $m$-step return map
$R_c$ is a single $m^4$-cycle on $A_m$. -/
theorem return_criterion (m : ℕ) [NeZero m] (c : ZMod 5)
    (hbij : ∀ t : ZMod m, Function.Bijective (layerMap m t c)) :
    (colorDigraph m c).HasDirectedHamiltonCycle ↔ IsSingleCycle (colorReturnMap m c) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hN : Fintype.card (Vertex m) = m * Fintype.card (RootFlat m) :=
    card_vertex_eq_mul_card_rootFlat m
  have : NeZero (Fintype.card (RootFlat m)) := by
    rw [card_rootFlat]; exact ⟨pow_ne_zero 4 (NeZero.ne m)⟩
  have : NeZero (Fintype.card (Vertex m)) := by
    rw [card_vertex]; exact ⟨pow_ne_zero 5 (NeZero.ne m)⟩
  have hHam_iff :
      (colorDigraph m c).HasDirectedHamiltonCycle ↔ IsSingleCycle (torusColorStep m c) := by
    rw [Digraph.hasDirectedHamiltonCycle_iff, isSingleCycle_iff]
    constructor
    · rintro ⟨e, he⟩
      exact ⟨inferInstance, e, fun r ↦ ((colorDigraph_adj c (e r) (e (r + 1))).mp (he r)).symm⟩
    · rintro ⟨_, e, he⟩
      exact ⟨e, fun r ↦ (colorDigraph_adj c (e r) (e (r + 1))).mpr (he r).symm⟩
  rw [hHam_iff]
  constructor
  · intro hSC
    rw [isSingleCycle_iff] at hSC ⊢
    obtain ⟨_, e, he⟩ := hSC
    let r₀ : ZMod (Fintype.card (Vertex m)) := e.symm (unIotaLayer m 0 0)
    let e' : ZMod (Fintype.card (Vertex m)) ≃ Vertex m := (Equiv.addLeft r₀).trans e
    have he'_zero : e' 0 = unIotaLayer m 0 0 := by simp [e', r₀]
    have he'_step : ∀ r, torusColorStep m c (e' r) = e' (r + 1) := by
      intro r
      change torusColorStep m c (e (r₀ + r)) = e (r₀ + (r + 1))
      rw [he, add_assoc]
    have hsig_nat :
        ∀ k : ℕ, sigmaSum m (e' (k : ZMod (Fintype.card (Vertex m)))) = (k : ZMod m) := by
      intro k
      induction k with
      | zero => simp [he'_zero]
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, ← he'_step, torusColorStep_apply, sigmaSum_add_stdBasis,
          ih, Nat.cast_add, Nat.cast_one]
    let f : ZMod (Fintype.card (RootFlat m)) → RootFlat m :=
      fun k ↦ iotaRootFlat m (e' ((m * k.val : ℕ) : ZMod (Fintype.card (Vertex m))))
    have hf_lift : ∀ k : ZMod (Fintype.card (RootFlat m)),
        unIotaLayer m 0 (f k) = e' ((m * k.val : ℕ) : ZMod (Fintype.card (Vertex m))) := by
      intro k
      have hs : sigmaSum m (e' ((m * k.val : ℕ) : ZMod (Fintype.card (Vertex m)))) = 0 := by
        rw [hsig_nat, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      have hrecon :=
        unIotaLayer_sigmaSum_iotaRootFlat m
          (e' ((m * k.val : ℕ) : ZMod (Fintype.card (Vertex m))))
      rw [hs] at hrecon
      exact hrecon
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hk
      have h1 : e' ((m * k₁.val : ℕ) : ZMod (Fintype.card (Vertex m))) =
          e' ((m * k₂.val : ℕ) : ZMod (Fintype.card (Vertex m))) := by
        rw [← hf_lift k₁, ← hf_lift k₂, hk]
      have h2 := e'.injective h1
      have hlt₁ : m * k₁.val < Fintype.card (Vertex m) :=
        lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k₁) hm_pos) hN.symm
      have hlt₂ : m * k₂.val < Fintype.card (Vertex m) :=
        lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt k₂) hm_pos) hN.symm
      have hval := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hm_pos hval)
    have hf_bij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hf_inj, ZMod.card _⟩
    refine ⟨inferInstance, Equiv.ofBijective f hf_bij, fun k ↦ ?_⟩
    change colorReturnMap m c (f k) = f (k + 1)
    apply (unIotaLayer_inj (m := m) (t₁ := 0) (t₂ := 0) ?_).2
    rw [← iterate_torusColorStep_m_unIotaLayer_zero, hf_lift k, hf_lift (k + 1),
      IsSingleCycle.iterate_apply he'_step, zmod_natCast_mul_add_eq hN k]
  · intro hSC
    rw [isSingleCycle_iff] at hSC ⊢
    obtain ⟨_, e, he⟩ := hSC
    let M := Fintype.card (RootFlat m)
    let N := Fintype.card (Vertex m)
    let F : ZMod N → Vertex m := fun n ↦
      unIotaLayer m ((n.val % m : ℕ) : ZMod m)
        (layerMapIter m c (n.val % m) (e ((n.val / m : ℕ) : ZMod M)))
    have hF_inj : Function.Injective F := by
      intro n₁ n₂ hn
      obtain ⟨hremZ, hiter⟩ := unIotaLayer_inj hn
      have hrem : n₁.val % m = n₂.val % m := by
        have h := congrArg ZMod.val hremZ
        rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hm_pos),
          ZMod.val_natCast_of_lt (Nat.mod_lt _ hm_pos)] at h
      rw [hrem] at hiter
      have hqZ : ((n₁.val / m : ℕ) : ZMod M) = ((n₂.val / m : ℕ) : ZMod M) :=
        e.injective ((bijective_layerMapIter m c hbij (n₂.val % m)).1 hiter)
      have hq₁ : n₁.val / m < M :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt n₁) hN)
      have hq₂ : n₂.val / m < M :=
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt n₂) hN)
      have hq : n₁.val / m = n₂.val / m := by
        have h := congrArg ZMod.val hqZ
        rwa [ZMod.val_natCast_of_lt hq₁, ZMod.val_natCast_of_lt hq₂] at h
      apply ZMod.val_injective
      rw [← Nat.div_add_mod n₁.val m, ← Nat.div_add_mod n₂.val m, hq, hrem]
    have hF_bij : Function.Bijective F := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hF_inj, ZMod.card _⟩
    refine ⟨inferInstance, Equiv.ofBijective F hF_bij, fun n ↦ ?_⟩
    change torusColorStep m c (F n) = F (n + 1)
    dsimp only [F]
    rw [torusColorStep_unIotaLayer, ← layerMapIter_succ, ← Nat.cast_one, ← Nat.cast_add]
    have hq_lt : n.val / m < M :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt n) hN)
    have hrem_lt : n.val % m < m := Nat.mod_lt _ hm_pos
    have hdecomp : m * (n.val / m) + n.val % m = n.val := Nat.div_add_mod n.val m
    by_cases hstep : n.val % m + 1 < m
    · have hn1_lt : n.val + 1 < N := by
        have h1 : m * (n.val / m) + m ≤ m * M := by
          calc
            m * (n.val / m) + m = m * (n.val / m + 1) := by ring
            _ ≤ m * M := Nat.mul_le_mul_left m hq_lt
        exact lt_of_lt_of_eq (by omega : n.val + 1 < m * M) hN.symm
      have hn1_val : (n + 1).val = n.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < N),
          Nat.mod_eq_of_lt hn1_lt]
      have hdiv : (n + 1).val / m = n.val / m := by
        conv_lhs => rw [hn1_val, ← hdecomp, add_assoc]
        rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hstep, add_zero]
      have hmod : (n + 1).val % m = n.val % m + 1 := by
        conv_lhs => rw [hn1_val, ← hdecomp, add_assoc]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hstep]
      rw [hdiv, hmod]
    · have hrem_eq : n.val % m + 1 = m := by omega
      rw [hrem_eq, ZMod.natCast_self, ← colorReturnMap_apply, he]
      have hn1_eq : n.val + 1 = m * (n.val / m + 1) := by
        calc
          n.val + 1 = m * (n.val / m) + (n.val % m + 1) := by omega
          _ = m * (n.val / m) + m := by rw [hrem_eq]
          _ = m * (n.val / m + 1) := by ring
      by_cases hq1 : n.val / m + 1 < M
      · have hn1_lt : n.val + 1 < N :=
          lt_of_lt_of_eq (by rw [hn1_eq]; exact Nat.mul_lt_mul_of_pos_left hq1 hm_pos) hN.symm
        have hn1_val : (n + 1).val = m * (n.val / m + 1) := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < N),
            Nat.mod_eq_of_lt hn1_lt, hn1_eq]
        rw [hn1_val, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hm_pos, layerMapIter_zero,
          Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      · have hq1_eq : n.val / m + 1 = M := by omega
        have hn1_val : (n + 1).val = 0 := by
          by_cases hN1 : N = 1
          · have hlt : (n + 1).val < 1 := hN1 ▸ ZMod.val_lt (n + 1)
            omega
          · have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
            rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < N),
              hn1_eq, hq1_eq]
            exact show (m * M) % N = 0 by rw [← hN, Nat.mod_self]
        rw [hn1_val, Nat.zero_mod, Nat.zero_div, layerMapIter_zero, Nat.cast_zero, Nat.cast_zero]
        have hcast : ((n.val / m : ℕ) : ZMod M) + 1 = 0 := by
          rw [← Nat.cast_one, ← Nat.cast_add, hq1_eq, ZMod.natCast_self]
        rw [hcast]

/-! ### Section 5 & Appendix A: Exact-Cover Certificate and Matching Lemma -/

/-- The image cell $\mathcal{C}_{Z,i} = \{y \in A_m : Z(y - q_i) = Z\}$
(`d5_odd.tex:289, 984`). -/
def imageCell (m : ℕ) (Z : Finset (ZMod 5)) (i : ZMod 5) : Set (RootFlat m) :=
  {y : RootFlat m | zeroSet (y - qVec m i) = Z}

@[simp]
theorem mem_imageCell_iff {m : ℕ} {Z : Finset (ZMod 5)} {i : ZMod 5} {y : RootFlat m} :
    y ∈ imageCell m Z i ↔ zeroSet (y - qVec m i) = Z := by rfl

/-- The 27 feasible zero-sets $Z \subseteq \mathbb{Z}_5$ with $|Z| \ne 4$
(`d5_odd.tex:188-189, 960`). -/
def feasibleZeroSets : Finset (Finset (ZMod 5)) :=
  Finset.univ.filter fun Z : Finset (ZMod 5) ↦ Z.card ≠ 4

@[simp]
theorem mem_feasibleZeroSets_iff {Z : Finset (ZMod 5)} :
    Z ∈ feasibleZeroSets ↔ Z.card ≠ 4 := by
  simp [feasibleZeroSets]

/-- There are exactly $27$ feasible root-flat zero-sets (`d5_odd.tex:303, 988`). -/
theorem card_feasibleZeroSets : feasibleZeroSets.card = 27 := by
  decide

/-- The matching condition $(\mathrm{MC})$ (`d5_odd.tex:293-295`): every $y \in A_m$ has a unique
direction $i \in \mathbb{Z}_5$ with $p(Z(y - q_i)) = i$. -/
def matchingCondition (m : ℕ) : Prop :=
  ∀ y : RootFlat m,
    (Finset.univ.filter fun i : ZMod 5 ↦ selectorP (zeroSet (y - qVec m i)) = i).card = 1

theorem matchingCondition_iff (m : ℕ) :
    matchingCondition m ↔
      ∀ y : RootFlat m,
        (Finset.univ.filter fun i : ZMod 5 ↦ selectorP (zeroSet (y - qVec m i)) = i).card = 1 := by
  rfl

/-- Symbolic coordinate class of $a \in \mathbb{Z}_m$: $0$ for $a = 0$, $1$ for $a = 1$, $2$ for
$a = -1$, and $3$ otherwise (`d5_odd.tex:949-953, 1088-1090`). -/
def coordClass {m : ℕ} (a : ZMod m) : Fin 4 :=
  if a = 0 then 0 else if a = 1 then 1 else if a = -1 then 2 else 3

theorem coordClass_apply {m : ℕ} (a : ZMod m) :
    coordClass a = if a = 0 then 0 else if a = 1 then 1 else if a = -1 then 2 else 3 := by rfl

/-- Symbolic predecessor zero-set induced by a coordinate-class pattern
$s : \mathbb{Z}_5 \to \mathrm{Fin}\,4$ and direction $i \in \mathbb{Z}_5$
(`d5_odd.tex:1060-1070`). -/
def symZeroSet (s : ZMod 5 → Fin 4) (i : ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.filter fun j : ZMod 5 ↦
    if i ≠ 4 ∧ j = i then s j = 1
    else if i ≠ 4 ∧ j = 4 then s j = 2
    else s j = 0

@[simp]
theorem mem_symZeroSet_iff {s : ZMod 5 → Fin 4} {i j : ZMod 5} :
    j ∈ symZeroSet s i ↔
      (if i ≠ 4 ∧ j = i then s j = 1
       else if i ≠ 4 ∧ j = 4 then s j = 2
       else s j = 0) := by
  simp [symZeroSet]

private theorem zmod_zero_ne_one {m : ℕ} (hm : 3 ≤ m) : (0 : ZMod m) ≠ 1 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have h1 : ((1 : ℕ) : ZMod m) = 0 := by simpa using h.symm
  have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp h1
  exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (by omega)

private theorem zmod_zero_ne_neg_one {m : ℕ} (hm : 3 ≤ m) : (0 : ZMod m) ≠ -1 := by
  intro h
  exact zmod_zero_ne_one hm (by linear_combination -h)

private theorem zmod_one_ne_neg_one {m : ℕ} (hm : 3 ≤ m) : (1 : ZMod m) ≠ -1 := by
  have : NeZero m := ⟨by omega⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination h
  have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private theorem coordClass_eq_zero_iff {m : ℕ} (a : ZMod m) :
    coordClass a = 0 ↔ a = 0 := by
  rw [coordClass_apply]
  split_ifs <;> simp_all

private theorem coordClass_eq_one_iff {m : ℕ} (hm : 3 ≤ m) (a : ZMod m) :
    coordClass a = 1 ↔ a = 1 := by
  rw [coordClass_apply]
  have h01 := zmod_zero_ne_one hm
  split_ifs <;> simp_all

private theorem coordClass_eq_two_iff {m : ℕ} (hm : 3 ≤ m) (a : ZMod m) :
    coordClass a = 2 ↔ a = -1 := by
  rw [coordClass_apply]
  have h0n := zmod_zero_ne_neg_one hm
  have h1n := zmod_one_ne_neg_one hm
  split_ifs <;> simp_all

/-- For every modulus $m \ge 3$ and $y \in A_m$, the predecessor zero-set $Z(y - q_i)$ depends only
on the coordinate classes `coordClass (y.1 j)` (`d5_odd.tex:948-953, 1088-1090`). -/
theorem zeroSet_sub_qVec_eq_symZeroSet {m : ℕ} (hm : 3 ≤ m) (y : RootFlat m) (i : ZMod 5) :
    zeroSet (y - qVec m i) = symZeroSet (fun j ↦ coordClass (y.1 j)) i := by
  ext j
  simp only [mem_zeroSet_iff, mem_symZeroSet_iff, AddSubgroup.coe_sub, Pi.sub_apply, qVec_apply]
  by_cases hi4 : i = 4
  · subst hi4
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, sub_self, sub_zero,
      coordClass_eq_zero_iff]
  · by_cases hji : j = i
    · subst hji
      simp only [hi4, ne_eq, not_false_eq_true, and_self, ↓reduceIte, sub_zero,
        sub_eq_zero, coordClass_eq_one_iff hm]
    · by_cases hj4 : j = 4
      · subst hj4
        simp only [hi4, ne_eq, not_false_eq_true, hji, and_false, ↓reduceIte, and_self,
          zero_sub, sub_neg_eq_add, add_eq_zero_iff_eq_neg, coordClass_eq_two_iff hm]
      · simp only [hi4, ne_eq, not_false_eq_true, hji, and_false, ↓reduceIte, hj4,
          sub_self, sub_zero, coordClass_eq_zero_iff]

/-- Computable 5-bit lookup of Table 2 (`d5_odd.tex:960-977`) for kernel `decide` certificates. -/
private def selectorPMask (b0 b1 b2 b3 b4 : Bool) : Fin 5 :=
  match b0, b1, b2, b3, b4 with
  | false, false, false, false, false => 0 -- ∅
  | true,  false, false, false, false => 0 -- {0}
  | false, true,  false, false, false => 0 -- {1}
  | false, false, true,  false, false => 0 -- {2}
  | false, false, false, true,  false => 4 -- {3}
  | false, false, false, false, true  => 1 -- {4}
  | true,  true,  false, false, false => 0 -- {0, 1}
  | true,  false, true,  false, false => 0 -- {0, 2}
  | true,  false, false, true,  false => 2 -- {0, 3}
  | true,  false, false, false, true  => 1 -- {0, 4}
  | false, true,  true,  false, false => 4 -- {1, 2}
  | false, true,  false, true,  false => 4 -- {1, 3}
  | false, true,  false, false, true  => 1 -- {1, 4}
  | false, false, true,  true,  false => 1 -- {2, 3}
  | false, false, true,  false, true  => 3 -- {2, 4}
  | false, false, false, true,  true  => 4 -- {3, 4}
  | true,  true,  true,  false, false => 4 -- {0, 1, 2}
  | true,  true,  false, true,  false => 2 -- {0, 1, 3}
  | true,  true,  false, false, true  => 1 -- {0, 1, 4}
  | true,  false, true,  true,  false => 2 -- {0, 2, 3}
  | true,  false, true,  false, true  => 3 -- {0, 2, 4}
  | true,  false, false, true,  true  => 1 -- {0, 3, 4}
  | false, true,  true,  true,  false => 1 -- {1, 2, 3}
  | false, true,  true,  false, true  => 4 -- {1, 2, 4}
  | false, true,  false, true,  true  => 4 -- {1, 3, 4}
  | false, false, true,  true,  true  => 3 -- {2, 3, 4}
  | true,  true,  true,  true,  true  => 0 -- {0, 1, 2, 3, 4}
  | _,     _,     _,     _,     _     => 0 -- size-4 fallback (infeasible)

private theorem feasible_cases (Z : Finset (ZMod 5)) (hZ : Z.card ≠ 4) :
    Z = ∅ ∨ Z = {0} ∨ Z = {1} ∨ Z = {2} ∨ Z = {3} ∨ Z = {4} ∨
    Z = {0, 1} ∨ Z = {0, 2} ∨ Z = {0, 3} ∨ Z = {0, 4} ∨
    Z = {1, 2} ∨ Z = {1, 3} ∨ Z = {1, 4} ∨ Z = {2, 3} ∨ Z = {2, 4} ∨ Z = {3, 4} ∨
    Z = {0, 1, 2} ∨ Z = {0, 1, 3} ∨ Z = {0, 1, 4} ∨ Z = {0, 2, 3} ∨ Z = {0, 2, 4} ∨
    Z = {0, 3, 4} ∨ Z = {1, 2, 3} ∨ Z = {1, 2, 4} ∨ Z = {1, 3, 4} ∨ Z = {2, 3, 4} ∨
    Z = {0, 1, 2, 3, 4} := by
  revert Z
  decide

private theorem selectorP_eq_selectorPMask {Z : Finset (ZMod 5)} (hZ : Z.card ≠ 4) :
    selectorP Z =
      (((selectorPMask (decide ((0 : ZMod 5) ∈ Z)) (decide ((1 : ZMod 5) ∈ Z))
        (decide ((2 : ZMod 5) ∈ Z)) (decide ((3 : ZMod 5) ∈ Z))
        (decide ((4 : ZMod 5) ∈ Z))).val : ℕ) : ZMod 5) := by
  rcases selectorP_table_values with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
     h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26⟩
  rcases feasible_cases Z hZ with
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

private def boolCount5 (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat

private def symBit (a0 a1 a2 a3 a4 : Fin 4) (i j : Fin 5) : Bool :=
  let aj := match j with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  if i != 4 && j == i then aj == 1
  else if i != 4 && j == 4 then aj == 2
  else aj == 0

private def symHit (a0 a1 a2 a3 a4 : Fin 4) (i : Fin 5) : Bool :=
  selectorPMask (symBit a0 a1 a2 a3 a4 i 0) (symBit a0 a1 a2 a3 a4 i 1)
    (symBit a0 a1 a2 a3 a4 i 2) (symBit a0 a1 a2 a3 a4 i 3) (symBit a0 a1 a2 a3 a4 i 4) == i

private def symFeasible (a0 a1 a2 a3 a4 : Fin 4) : Bool :=
  (boolCount5 (symBit a0 a1 a2 a3 a4 0 0) (symBit a0 a1 a2 a3 a4 0 1)
    (symBit a0 a1 a2 a3 a4 0 2) (symBit a0 a1 a2 a3 a4 0 3) (symBit a0 a1 a2 a3 a4 0 4) != 4) &&
  (boolCount5 (symBit a0 a1 a2 a3 a4 1 0) (symBit a0 a1 a2 a3 a4 1 1)
    (symBit a0 a1 a2 a3 a4 1 2) (symBit a0 a1 a2 a3 a4 1 3) (symBit a0 a1 a2 a3 a4 1 4) != 4) &&
  (boolCount5 (symBit a0 a1 a2 a3 a4 2 0) (symBit a0 a1 a2 a3 a4 2 1)
    (symBit a0 a1 a2 a3 a4 2 2) (symBit a0 a1 a2 a3 a4 2 3) (symBit a0 a1 a2 a3 a4 2 4) != 4) &&
  (boolCount5 (symBit a0 a1 a2 a3 a4 3 0) (symBit a0 a1 a2 a3 a4 3 1)
    (symBit a0 a1 a2 a3 a4 3 2) (symBit a0 a1 a2 a3 a4 3 3) (symBit a0 a1 a2 a3 a4 3 4) != 4) &&
  (boolCount5 (symBit a0 a1 a2 a3 a4 4 0) (symBit a0 a1 a2 a3 a4 4 1)
    (symBit a0 a1 a2 a3 a4 4 2) (symBit a0 a1 a2 a3 a4 4 3) (symBit a0 a1 a2 a3 a4 4 4) != 4)

private theorem sym_matching_check :
    ∀ a0 a1 a2 a3 a4 : Fin 4,
      symFeasible a0 a1 a2 a3 a4 = true →
      boolCount5 (symHit a0 a1 a2 a3 a4 0) (symHit a0 a1 a2 a3 a4 1)
        (symHit a0 a1 a2 a3 a4 2) (symHit a0 a1 a2 a3 a4 3)
        (symHit a0 a1 a2 a3 a4 4) = 1 := by
  decide

private theorem decide_fin5_cast_eq (p k : Fin 5) :
    decide (((p.val : ℕ) : ZMod 5) = ((k.val : ℕ) : ZMod 5)) = (p == k) := by
  decide +revert

private theorem card_finset_zmod5_eq_boolCount5 (Z : Finset (ZMod 5)) :
    Z.card = boolCount5 (decide ((0 : ZMod 5) ∈ Z)) (decide ((1 : ZMod 5) ∈ Z))
      (decide ((2 : ZMod 5) ∈ Z)) (decide ((3 : ZMod 5) ∈ Z))
      (decide ((4 : ZMod 5) ∈ Z)) := by
  revert Z
  decide

private theorem card_filter_zmod5_eq_boolCount5 (p : ZMod 5 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      boolCount5 (decide (p 0)) (decide (p 1)) (decide (p 2)) (decide (p 3)) (decide (p 4)) := by
  rw [card_finset_zmod5_eq_boolCount5]
  simp

/-- Equivalence between the 27-cell exact-cover property of Appendix A and the matching condition
$(\mathrm{MC})$ (`d5_odd.tex:1047-1053`). -/
theorem exact_cover_iff_matchingCondition (m : ℕ) :
    (Set.Pairwise (feasibleZeroSets : Set (Finset (ZMod 5)))
        (fun Z₁ Z₂ ↦ Disjoint (imageCell m Z₁ (selectorP Z₁))
          (imageCell m Z₂ (selectorP Z₂))) ∧
      (⋃ Z ∈ feasibleZeroSets, imageCell m Z (selectorP Z)) = Set.univ) ↔
    matchingCondition m := by
  constructor
  · rintro ⟨hdisj, hcover⟩ y
    rw [Finset.card_eq_one]
    have hy : y ∈ ⋃ Z ∈ feasibleZeroSets, imageCell m Z (selectorP Z) := by
      rw [hcover]; trivial
    simp only [Set.mem_iUnion] at hy
    obtain ⟨Z, hZ, hyZ⟩ := hy
    refine ⟨selectorP Z, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      let Z' := zeroSet (y - qVec m i)
      have hZ' : Z' ∈ feasibleZeroSets :=
        mem_feasibleZeroSets_iff.mpr (card_zeroSet_ne_four (y - qVec m i))
      have hyZ' : y ∈ imageCell m Z' (selectorP Z') := by
        rw [mem_imageCell_iff, hi]
      have hZZ' : Z = Z' := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hZ hZ' hne) hyZ hyZ'
      rw [← hi]
      exact congrArg selectorP hZZ'.symm
    · rintro rfl
      rw [mem_imageCell_iff] at hyZ
      rw [hyZ]
  · intro hMC
    refine ⟨?_, ?_⟩
    · intro Z₁ hZ₁ Z₂ hZ₂ hne
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      rw [mem_imageCell_iff] at hy₁ hy₂
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hMC y)
      have h1 : selectorP Z₁ = i := by
        have hmem : selectorP Z₁ ∈ Finset.univ.filter
            (fun j : ZMod 5 ↦ selectorP (zeroSet (y - qVec m j)) = j) := by
          simp [hy₁]
        rw [hi, Finset.mem_singleton] at hmem
        exact hmem
      have h2 : selectorP Z₂ = i := by
        have hmem : selectorP Z₂ ∈ Finset.univ.filter
            (fun j : ZMod 5 ↦ selectorP (zeroSet (y - qVec m j)) = j) := by
          simp [hy₂]
        rw [hi, Finset.mem_singleton] at hmem
        exact hmem
      exact hne (by rw [← hy₁, ← hy₂, h1, h2])
    · ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (hMC y)
      have hmem : i ∈ Finset.univ.filter
          (fun j : ZMod 5 ↦ selectorP (zeroSet (y - qVec m j)) = j) := by
        rw [hi]; exact Finset.mem_singleton_self i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      refine ⟨zeroSet (y - qVec m i),
        mem_feasibleZeroSets_iff.mpr (card_zeroSet_ne_four (y - qVec m i)), ?_⟩
      rw [mem_imageCell_iff, hmem]

/-- Lemma `lem:exactcover` (`d5_odd.tex:298-306`): for every $m \ge 3$ (in particular every odd
$m \ge 3$), the matching condition $(\mathrm{MC})$ holds on $A_m$. -/
theorem exact_cover_certificate (m : ℕ) (hm : 3 ≤ m) :
    matchingCondition m := by
  intro y
  let a0 := coordClass (y.1 0)
  let a1 := coordClass (y.1 1)
  let a2 := coordClass (y.1 2)
  let a3 := coordClass (y.1 3)
  let a4 := coordClass (y.1 4)
  have hZ : ∀ i : ZMod 5, zeroSet (y - qVec m i) = symZeroSet (fun j ↦ coordClass (y.1 j)) i :=
    zeroSet_sub_qVec_eq_symZeroSet hm y
  have hmem : ∀ (i j : Fin 5),
      decide (((j.val : ℕ) : ZMod 5) ∈ zeroSet (y - qVec m ((i.val : ℕ) : ZMod 5))) =
        symBit a0 a1 a2 a3 a4 i j := by
    intro i j
    simp only [hZ ((i.val : ℕ) : ZMod 5), mem_symZeroSet_iff]
    fin_cases i <;> fin_cases j <;>
      (dsimp only [symBit, a0, a1, a2, a3, a4]; generalize coordClass _ = c; revert c; decide)
  have hc : ∀ i : Fin 5,
      boolCount5 (symBit a0 a1 a2 a3 a4 i 0) (symBit a0 a1 a2 a3 a4 i 1)
        (symBit a0 a1 a2 a3 a4 i 2) (symBit a0 a1 a2 a3 a4 i 3)
        (symBit a0 a1 a2 a3 a4 i 4) ≠ 4 := by
    intro i
    have h := card_zeroSet_ne_four (y - qVec m ((i.val : ℕ) : ZMod 5))
    rw [card_finset_zmod5_eq_boolCount5] at h
    simpa only [show (0 : ZMod 5) = (((0 : Fin 5).val : ℕ) : ZMod 5) from rfl,
      show (1 : ZMod 5) = (((1 : Fin 5).val : ℕ) : ZMod 5) from rfl,
      show (2 : ZMod 5) = (((2 : Fin 5).val : ℕ) : ZMod 5) from rfl,
      show (3 : ZMod 5) = (((3 : Fin 5).val : ℕ) : ZMod 5) from rfl,
      show (4 : ZMod 5) = (((4 : Fin 5).val : ℕ) : ZMod 5) from rfl, hmem] using h
  have hfeas : symFeasible a0 a1 a2 a3 a4 = true := by
    simp only [symFeasible, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨hc 0, hc 1⟩, hc 2⟩, hc 3⟩, hc 4⟩
  have hhit : ∀ i : Fin 5,
      decide (selectorP (zeroSet (y - qVec m ((i.val : ℕ) : ZMod 5))) = ((i.val : ℕ) : ZMod 5)) =
        symHit a0 a1 a2 a3 a4 i := by
    intro i
    rw [selectorP_eq_selectorPMask (card_zeroSet_ne_four _), decide_fin5_cast_eq]
    simp only [show (0 : ZMod 5) = (((0 : Fin 5).val : ℕ) : ZMod 5) from rfl,
      show (1 : ZMod 5) = (((1 : Fin 5).val : ℕ) : ZMod 5) from rfl,
      show (2 : ZMod 5) = (((2 : Fin 5).val : ℕ) : ZMod 5) from rfl,
      show (3 : ZMod 5) = (((3 : Fin 5).val : ℕ) : ZMod 5) from rfl,
      show (4 : ZMod 5) = (((4 : Fin 5).val : ℕ) : ZMod 5) from rfl, hmem, symHit]
  rw [card_filter_zmod5_eq_boolCount5]
  simpa only [show (0 : ZMod 5) = (((0 : Fin 5).val : ℕ) : ZMod 5) from rfl,
    show (1 : ZMod 5) = (((1 : Fin 5).val : ℕ) : ZMod 5) from rfl,
    show (2 : ZMod 5) = (((2 : Fin 5).val : ℕ) : ZMod 5) from rfl,
    show (3 : ZMod 5) = (((3 : Fin 5).val : ℕ) : ZMod 5) from rfl,
    show (4 : ZMod 5) = (((4 : Fin 5).val : ℕ) : ZMod 5) from rfl, hhit] using
    sym_matching_check a0 a1 a2 a3 a4 hfeas

/-- Lemma `lem:exactcoverappendix` (`d5_odd.tex:1047-1092`): for every $m \ge 3$ (in particular
every odd $m \ge 3$), the 27 image cells $\mathcal{C}_{Z, p(Z)}$ ($Z \in \text{feasibleZeroSets}$)
are pairwise disjoint and cover $A_m$, and equivalently `matchingCondition m` holds. -/
theorem exact_cover_appendix (m : ℕ) (hm : 3 ≤ m) :
    (Set.Pairwise (feasibleZeroSets : Set (Finset (ZMod 5)))
        (fun Z₁ Z₂ ↦ Disjoint (imageCell m Z₁ (selectorP Z₁))
          (imageCell m Z₂ (selectorP Z₂))) ∧
      (⋃ Z ∈ feasibleZeroSets, imageCell m Z (selectorP Z)) = Set.univ) ∧
    matchingCondition m := by
  have hMC := exact_cover_certificate m hm
  exact ⟨(exact_cover_iff_matchingCondition m).mpr hMC, hMC⟩

/-- Lemma `lem:matching` (`d5_odd.tex:308-319`): for every $m \ge 3$ (in particular every odd
$m \ge 3$), the color-0 non-constant layer map $P$ and every colored layer map $P_{t,c}$ are
bijections on $A_m$. -/
theorem matching_table_lemma (m : ℕ) (hm : 3 ≤ m) :
    Function.Bijective (layerMapP m) ∧
    ∀ (t : ZMod m) (c : ZMod 5), Function.Bijective (layerMap m t c) := by
  have hP : Function.Bijective (layerMapP m) := by
    rw [Function.bijective_iff_existsUnique]
    intro y
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (exact_cover_certificate m hm y)
    have hi_iff : ∀ j : ZMod 5, selectorP (zeroSet (y - qVec m j)) = j ↔ j = i := by
      intro j
      have h := Finset.ext_iff.mp hi j
      simpa using h
    refine ⟨y - qVec m i, ?_, ?_⟩
    · dsimp only
      rw [layerMapP_apply, (hi_iff i).mpr rfl, sub_add_cancel]
    · intro w hw
      rw [layerMapP_apply] at hw
      set j := selectorP (zeroSet w)
      have hw_eq : w = y - qVec m j := eq_sub_of_add_eq hw
      have hj : selectorP (zeroSet (y - qVec m j)) = j := by rw [← hw_eq]
      rw [hw_eq, (hi_iff j).mp hj]
  have hPc : ∀ c : ZMod 5, Function.Bijective (nonConstLayerMap m c) := by
    intro c
    have hfun : nonConstLayerMap m c =
        (fun x ↦ x + qVec m (4 + c)) ∘ (coordRot m c) ∘ (layerMapP m) ∘ (coordRot m c).symm := by
      funext w
      simp only [Function.comp_apply]
      have h := nonConstLayerMap_coordRot m c ((coordRot m c).symm w)
      simpa using h
    rw [hfun]
    exact ((Equiv.addRight (qVec m (4 + c))).bijective).comp
      ((coordRot m c).bijective.comp (hP.comp (coordRot m c).symm.bijective))
  refine ⟨hP, fun t c ↦ ?_⟩
  have hfun : layerMap m t c =
      if m = 3 then
        if t.val = 0 then fun w ↦ w + qVec m (c + 4)
        else if t.val = 1 then nonConstLayerMap m c
        else fun w ↦ w + qVec m (c + 3)
      else
        if t.val = 0 then fun w ↦ w + qVec m c
        else if t.val = 1 then nonConstLayerMap m c
        else if t.val = 2 then fun w ↦ w + qVec m (c + 3)
        else if t.val = 3 then fun w ↦ w + qVec m (c + 4)
        else fun w ↦ w + qVec m c := by
    funext w
    rw [layerMap_apply, directionSchedule_apply, directionSchedule3_apply,
      directionScheduleGe5_apply]
    split_ifs <;> simp [nonConstLayerMap_apply]
  rw [hfun]
  split_ifs
  · exact (Equiv.addRight _).bijective
  · exact hPc c
  · exact (Equiv.addRight _).bijective
  · exact (Equiv.addRight _).bijective
  · exact hPc c
  · exact (Equiv.addRight _).bijective
  · exact (Equiv.addRight _).bijective
  · exact (Equiv.addRight _).bijective

/-- For every $m \ge 3$ (in particular every odd $m \ge 3$), the normalized return map
$G : A_m \to A_m$ is a bijection (`d5_odd.tex:880`). -/
theorem bijective_normalizedReturnG (m : ℕ) (hm : 3 ≤ m) :
    Function.Bijective (normalizedReturnG m) := by
  have hfun : normalizedReturnG m =
      (fun x ↦ x + (-3 • qVec m 0 + qVec m 3)) ∘ layerMapP m := by
    funext w
    simp only [Function.comp_apply, normalizedReturnG_apply, layerMapP_apply]
    abel
  rw [hfun]
  exact (Equiv.addRight _).bijective.comp (matching_table_lemma m hm).1

/-! ### Section 6: Conjugacy of $R_c$, $G_c$, and $G$ (`d5_odd.tex:322-355`) -/

private theorem rootFlat_nsmul_self (m : ℕ) (v : RootFlat m) : m • v = 0 := by
  ext j
  simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddSubgroup.coe_zero, Pi.zero_apply]

private theorem rootFlat_sub_four_nsmul {m : ℕ} (hm : 4 ≤ m) (v : RootFlat m) :
    (m - 4) • v = (-4 : ℤ) • v := by
  have h1 : (m - 4) • v + 4 • v = 0 := by
    rw [← add_nsmul, Nat.sub_add_cancel hm, rootFlat_nsmul_self]
  have h2 : (-4 : ℤ) • v + 4 • v = 0 := by
    rw [← natCast_zsmul v 4, ← add_zsmul]
    norm_num
  exact add_right_cancel (h1.trans h2.symm)

private theorem layerMapIter_add_four_ge5 {m : ℕ} (hm : 4 ≤ m) (c : ZMod 5) (w : RootFlat m) :
    ∀ r : ℕ, 4 + r ≤ m →
      layerMapIter m c (4 + r) w = layerMapIter m c 4 w + r • qVec m c
  | 0, _ => by simp
  | r + 1, hr => by
    have : NeZero m := ⟨by omega⟩
    have ih := layerMapIter_add_four_ge5 hm c w r (by omega)
    have hm3 : m ≠ 3 := by omega
    have hlt : 4 + r < m := by omega
    have hval : ((4 + r : ℕ) : ZMod m).val = 4 + r := ZMod.val_natCast_of_lt hlt
    rw [show 4 + (r + 1) = (4 + r) + 1 by omega, layerMapIter_succ, ih, layerMap_apply,
      directionSchedule_apply, directionScheduleGe5_apply, hval]
    have h0 : 4 + r ≠ 0 := by omega
    have h1 : 4 + r ≠ 1 := by omega
    have h2 : 4 + r ≠ 2 := by omega
    have h3 : 4 + r ≠ 3 := by omega
    simp only [hm3, h0, h1, h2, h3, ↓reduceIte, succ_nsmul]
    abel

/-- Closed form for $R_c$ when $m \ge 4$ (in particular odd $m \ge 5$) (`d5_odd.tex:328-332`):
$R_c(w) = P_c(w + q_c) - 4q_c + q_{c+3} + q_{c+4}$. -/
theorem colorReturnMap_eq_ge5 (m : ℕ) (hm : 4 ≤ m) (c : ZMod 5) (w : RootFlat m) :
    colorReturnMap m c w =
      nonConstLayerMap m c (w + qVec m c) +
        (-4 • qVec m c + qVec m (c + 3) + qVec m (c + 4)) := by
  have : NeZero m := ⟨by omega⟩
  have hm3 : m ≠ 3 := by omega
  have hv0 : ((0 : ℕ) : ZMod m).val = 0 := ZMod.val_natCast_of_lt (by omega)
  have hv1 : ((1 : ℕ) : ZMod m).val = 1 := ZMod.val_natCast_of_lt (by omega)
  have hv2 : ((2 : ℕ) : ZMod m).val = 2 := ZMod.val_natCast_of_lt (by omega)
  have hv3 : ((3 : ℕ) : ZMod m).val = 3 := ZMod.val_natCast_of_lt (by omega)
  have h1 : layerMapIter m c 1 w = w + qVec m c := by
    rw [layerMapIter_succ, layerMapIter_zero, layerMap_apply, directionSchedule_apply,
      directionScheduleGe5_apply, hv0]
    simp [hm3]
  have h2 : layerMapIter m c 2 w = nonConstLayerMap m c (w + qVec m c) := by
    rw [layerMapIter_succ, h1, layerMap_apply, directionSchedule_apply,
      directionScheduleGe5_apply, hv1]
    simp [hm3, nonConstLayerMap_apply]
  have h3 : layerMapIter m c 3 w = nonConstLayerMap m c (w + qVec m c) + qVec m (c + 3) := by
    rw [layerMapIter_succ, h2, layerMap_apply, directionSchedule_apply,
      directionScheduleGe5_apply, hv2]
    simp [hm3]
  have h4 : layerMapIter m c 4 w =
      nonConstLayerMap m c (w + qVec m c) + qVec m (c + 3) + qVec m (c + 4) := by
    rw [layerMapIter_succ, h3, layerMap_apply, directionSchedule_apply,
      directionScheduleGe5_apply, hv3]
    simp [hm3]
  have hm_split : layerMapIter m c m w = layerMapIter m c (4 + (m - 4)) w :=
    congrArg (fun k ↦ layerMapIter m c k w) (by omega)
  rw [colorReturnMap_apply, hm_split, layerMapIter_add_four_ge5 hm c w (m - 4) (by omega), h4,
    rootFlat_sub_four_nsmul hm]
  abel

/-- Conjugacy $G_c \circ T_c = T_c \circ R_c$ for $m \ge 4$ (`d5_odd.tex:333-336`). -/
theorem normalizedColorReturn_conj_ge5 (m : ℕ) (hm : 4 ≤ m) (c : ZMod 5) (w : RootFlat m) :
    normalizedColorReturn m c (w + qVec m c) = colorReturnMap m c w + qVec m c := by
  rw [normalizedColorReturn_apply, colorReturnMap_eq_ge5 m hm c w]
  abel

/-- Closed form for $R_c$ when $m = 3$ (`d5_odd.tex:337-340`):
$R_c(w) = P_c(w + q_{c+4}) + q_{c+3}$. -/
theorem colorReturnMap_eq_three (c : ZMod 5) (w : RootFlat 3) :
    colorReturnMap 3 c w = nonConstLayerMap 3 c (w + qVec 3 (c + 4)) + qVec 3 (c + 3) := by
  have hv1 : ((1 : ℕ) : ZMod 3).val = 1 := by decide
  have hv2 : ((2 : ℕ) : ZMod 3).val = 2 := by decide
  have h1 : layerMapIter 3 c 1 w = w + qVec 3 (c + 4) := by
    rw [layerMapIter_succ, layerMapIter_zero, layerMap_apply, directionSchedule_apply,
      directionSchedule3_apply]
    simp
  have h2 : layerMapIter 3 c 2 w = nonConstLayerMap 3 c (w + qVec 3 (c + 4)) := by
    rw [layerMapIter_succ, h1, layerMap_apply, directionSchedule_apply, directionSchedule3_apply,
      hv1]
    simp [nonConstLayerMap_apply]
  rw [colorReturnMap_apply, layerMapIter_succ, h2, layerMap_apply, directionSchedule_apply,
    directionSchedule3_apply, hv2]
  simp

/-- Conjugacy $G_c \circ T_{c+4} = T_{c+4} \circ R_c$ for $m = 3$ (`d5_odd.tex:341-342`). -/
theorem normalizedColorReturn_conj_three (c : ZMod 5) (w : RootFlat 3) :
    normalizedColorReturn 3 c (w + qVec 3 (c + 4)) = colorReturnMap 3 c w + qVec 3 (c + 4) := by
  rw [normalizedColorReturn_apply, colorReturnMap_eq_three c w]
  have h3 : (-3 : ℤ) • qVec 3 c = 0 := by
    change -((3 : ℕ) • qVec 3 c) = 0
    rw [rootFlat_nsmul_self, neg_zero]
  rw [h3]
  abel

/-- For every $m \ge 3$ and every color $c \in \mathbb{Z}_5$, $R_c$ is a single cycle if and
only if $G_c$ is a single cycle (`d5_odd.tex:342`). -/
theorem isSingleCycle_colorReturnMap_iff_normalizedColorReturn (m : ℕ) [NeZero m]
    (hm : 3 ≤ m) (c : ZMod 5) :
    IsSingleCycle (colorReturnMap m c) ↔ IsSingleCycle (normalizedColorReturn m c) := by
  by_cases hm3 : m = 3
  · subst hm3
    exact (isSingleCycle_conj_iff (Equiv.addRight (qVec 3 (c + 4)))
      (normalizedColorReturn_conj_three c)).symm
  · exact (isSingleCycle_conj_iff (Equiv.addRight (qVec m c))
      (normalizedColorReturn_conj_ge5 m (by omega) c)).symm

/-- For every $m \ge 3$ and every color $c \in \mathbb{Z}_5$, $R_c$ is a single cycle on $A_m$
if and only if the normalized color-0 return map $G$ is a single cycle on $A_m$
(`d5_odd.tex:342-354`). -/
theorem isSingleCycle_colorReturnMap_iff_normalizedReturnG (m : ℕ) [NeZero m]
    (hm : 3 ≤ m) (c : ZMod 5) :
    IsSingleCycle (colorReturnMap m c) ↔ IsSingleCycle (normalizedReturnG m) := by
  rw [isSingleCycle_colorReturnMap_iff_normalizedColorReturn m hm c]
  exact isSingleCycle_conj_iff (coordRot m c).toEquiv (normalizedColorReturn_coordRot m c)

/-! ### Appendix B & Lemma `lem:m3certificate`: The $m = 3$ Finite Return Certificate -/

/-- Explicit 81-cycle first-four-coordinate sequence $(w_0, w_1, w_2, w_3) \in (\mathbb{Z}_3)^4$
transcribed verbatim from Table 3 (`\label{tab:m3cycle}`, `d5_odd.tex:1135-1161`). -/
def m3CycleCoords (r : ZMod 81) : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  match r.val with
  | 0  => (0, 0, 0, 0) | 1  => (1, 0, 0, 1) | 2  => (1, 0, 0, 2)
  | 3  => (1, 0, 0, 0) | 4  => (1, 1, 0, 1) | 5  => (1, 1, 0, 0)
  | 6  => (1, 2, 0, 1) | 7  => (2, 2, 0, 2) | 8  => (2, 2, 0, 1)
  | 9  => (0, 2, 0, 2) | 10 => (1, 2, 0, 0) | 11 => (1, 2, 0, 2)
  | 12 => (2, 2, 0, 0) | 13 => (2, 0, 0, 1) | 14 => (2, 0, 0, 2)
  | 15 => (2, 0, 0, 0) | 16 => (2, 1, 0, 1) | 17 => (0, 1, 0, 2)
  | 18 => (0, 1, 0, 1) | 19 => (1, 1, 0, 2) | 20 => (2, 1, 0, 0)
  | 21 => (2, 1, 0, 2) | 22 => (0, 1, 0, 0) | 23 => (0, 1, 1, 1)
  | 24 => (0, 2, 1, 2) | 25 => (1, 2, 1, 0) | 26 => (1, 2, 1, 1)
  | 27 => (2, 2, 1, 2) | 28 => (0, 2, 1, 0) | 29 => (0, 0, 1, 1)
  | 30 => (1, 0, 1, 2) | 31 => (2, 0, 1, 0) | 32 => (2, 0, 1, 1)
  | 33 => (0, 0, 1, 2) | 34 => (0, 1, 1, 0) | 35 => (0, 1, 2, 1)
  | 36 => (1, 1, 2, 2) | 37 => (1, 2, 2, 0) | 38 => (1, 2, 2, 1)
  | 39 => (1, 0, 2, 2) | 40 => (2, 0, 2, 0) | 41 => (2, 0, 2, 1)
  | 42 => (0, 0, 2, 2) | 43 => (1, 0, 2, 0) | 44 => (1, 0, 2, 1)
  | 45 => (2, 0, 2, 2) | 46 => (2, 1, 2, 0) | 47 => (2, 1, 2, 1)
  | 48 => (2, 2, 2, 2) | 49 => (0, 2, 2, 0) | 50 => (0, 2, 0, 1)
  | 51 => (0, 2, 0, 0) | 52 => (0, 2, 1, 1) | 53 => (1, 2, 1, 2)
  | 54 => (1, 0, 1, 0) | 55 => (1, 0, 1, 1) | 56 => (1, 1, 1, 2)
  | 57 => (2, 1, 1, 0) | 58 => (2, 1, 1, 1) | 59 => (0, 1, 1, 2)
  | 60 => (1, 1, 1, 0) | 61 => (1, 1, 1, 1) | 62 => (2, 1, 1, 2)
  | 63 => (2, 2, 1, 0) | 64 => (2, 2, 1, 1) | 65 => (2, 0, 1, 2)
  | 66 => (0, 0, 1, 0) | 67 => (0, 0, 2, 1) | 68 => (0, 1, 2, 2)
  | 69 => (1, 1, 2, 0) | 70 => (1, 1, 2, 1) | 71 => (2, 1, 2, 2)
  | 72 => (0, 1, 2, 0) | 73 => (0, 2, 2, 1) | 74 => (1, 2, 2, 2)
  | 75 => (2, 2, 2, 0) | 76 => (2, 2, 2, 1) | 77 => (0, 2, 2, 2)
  | 78 => (0, 0, 2, 0) | 79 => (0, 0, 0, 1) | 80 => (0, 0, 0, 2)
  | _  => (0, 0, 0, 0)

/-- The $r$-th root-flat point $\alpha_r \in A_3$ from Table 3 (`d5_odd.tex:1113-1118`). -/
def m3CyclePoint (r : ZMod 81) : RootFlat 3 :=
  let t := m3CycleCoords r
  rootFlatOfFour t.1 t.2.1 t.2.2.1 t.2.2.2

theorem m3CyclePoint_apply (r : ZMod 81) :
    m3CyclePoint r =
      rootFlatOfFour (m3CycleCoords r).1 (m3CycleCoords r).2.1
        (m3CycleCoords r).2.2.1 (m3CycleCoords r).2.2.2 := by rfl

private def m3StepCoords (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3 :=
  let w₀ := t.1
  let w₁ := t.2.1
  let w₂ := t.2.2.1
  let w₃ := t.2.2.2
  let w₄ := -(w₀ + w₁ + w₂ + w₃)
  let p := selectorPMask (w₀ == 0) (w₁ == 0) (w₂ == 0) (w₃ == 0) (w₄ == 0)
  (w₀ + (if p == 0 then 1 else 0),
   w₁ + (if p == 1 then 1 else 0),
   w₂ + (if p == 2 then 1 else 0),
   w₃ + 1 + (if p == 3 then 1 else 0))

private theorem rootFlat_eq_of_four {m : ℕ} {w₁ w₂ : RootFlat m}
    (h0 : w₁.1 0 = w₂.1 0) (h1 : w₁.1 1 = w₂.1 1)
    (h2 : w₁.1 2 = w₂.1 2) (h3 : w₁.1 3 = w₂.1 3) : w₁ = w₂ := by
  apply RootFlat.ext
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · change w₁.1 4 = w₂.1 4
    rw [w₁.coord_four_eq, w₂.coord_four_eq, h0, h1, h2, h3]

private theorem normalizedReturnG_three_rootFlatOfFour
    (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) :
    normalizedReturnG 3 (rootFlatOfFour t.1 t.2.1 t.2.2.1 t.2.2.2) =
      let u := m3StepCoords t
      rootFlatOfFour u.1 u.2.1 u.2.2.1 u.2.2.2 := by
  set w := rootFlatOfFour t.1 t.2.1 t.2.2.1 t.2.2.2
  have hp : selectorP (zeroSet w) =
      (((selectorPMask (t.1 == 0) (t.2.1 == 0) (t.2.2.1 == 0) (t.2.2.2 == 0)
        (-(t.1 + t.2.1 + t.2.2.1 + t.2.2.2) == 0)).val : ℕ) : ZMod 5) := by
    rw [selectorP_eq_selectorPMask (card_zeroSet_ne_four w)]
    simp only [mem_zeroSet_iff, w, rootFlatOfFour_coe, mkVertex_zero, mkVertex_one, mkVertex_two,
      mkVertex_three, mkVertex_four]
    rfl
  obtain ⟨h0, h1, h2, h3, _⟩ := normalizedReturnG_coords 3 w
  rw [hp] at h0 h1 h2 h3
  have hsub3 : ∀ a : ZMod 3, a - 3 = a := by decide
  have hc0 : ∀ p : Fin 5, (((p.val : ℕ) : ZMod 5) = 0) ↔ (p == 0) = true := by decide
  have hc1 : ∀ p : Fin 5, (((p.val : ℕ) : ZMod 5) = 1) ↔ (p == 1) = true := by decide
  have hc2 : ∀ p : Fin 5, (((p.val : ℕ) : ZMod 5) = 2) ↔ (p == 2) = true := by decide
  have hc3 : ∀ p : Fin 5, (((p.val : ℕ) : ZMod 5) = 3) ↔ (p == 3) = true := by decide
  apply rootFlat_eq_of_four
  · rw [h0, hsub3]
    simp only [m3StepCoords, w, rootFlatOfFour_coe, mkVertex_zero, hc0]
  · rw [h1]
    simp only [m3StepCoords, w, rootFlatOfFour_coe, mkVertex_one, hc1]
  · rw [h2]
    simp only [m3StepCoords, w, rootFlatOfFour_coe, mkVertex_two, hc2]
  · rw [h3]
    simp only [m3StepCoords, w, rootFlatOfFour_coe, mkVertex_three, hc3]

private def m3CycleIndex (t : ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) : ZMod 81 :=
  match t.1.val, t.2.1.val, t.2.2.1.val, t.2.2.2.val with
  | 0, 0, 0, 0 => 0  | 1, 0, 0, 1 => 1  | 1, 0, 0, 2 => 2
  | 1, 0, 0, 0 => 3  | 1, 1, 0, 1 => 4  | 1, 1, 0, 0 => 5
  | 1, 2, 0, 1 => 6  | 2, 2, 0, 2 => 7  | 2, 2, 0, 1 => 8
  | 0, 2, 0, 2 => 9  | 1, 2, 0, 0 => 10 | 1, 2, 0, 2 => 11
  | 2, 2, 0, 0 => 12 | 2, 0, 0, 1 => 13 | 2, 0, 0, 2 => 14
  | 2, 0, 0, 0 => 15 | 2, 1, 0, 1 => 16 | 0, 1, 0, 2 => 17
  | 0, 1, 0, 1 => 18 | 1, 1, 0, 2 => 19 | 2, 1, 0, 0 => 20
  | 2, 1, 0, 2 => 21 | 0, 1, 0, 0 => 22 | 0, 1, 1, 1 => 23
  | 0, 2, 1, 2 => 24 | 1, 2, 1, 0 => 25 | 1, 2, 1, 1 => 26
  | 2, 2, 1, 2 => 27 | 0, 2, 1, 0 => 28 | 0, 0, 1, 1 => 29
  | 1, 0, 1, 2 => 30 | 2, 0, 1, 0 => 31 | 2, 0, 1, 1 => 32
  | 0, 0, 1, 2 => 33 | 0, 1, 1, 0 => 34 | 0, 1, 2, 1 => 35
  | 1, 1, 2, 2 => 36 | 1, 2, 2, 0 => 37 | 1, 2, 2, 1 => 38
  | 1, 0, 2, 2 => 39 | 2, 0, 2, 0 => 40 | 2, 0, 2, 1 => 41
  | 0, 0, 2, 2 => 42 | 1, 0, 2, 0 => 43 | 1, 0, 2, 1 => 44
  | 2, 0, 2, 2 => 45 | 2, 1, 2, 0 => 46 | 2, 1, 2, 1 => 47
  | 2, 2, 2, 2 => 48 | 0, 2, 2, 0 => 49 | 0, 2, 0, 1 => 50
  | 0, 2, 0, 0 => 51 | 0, 2, 1, 1 => 52 | 1, 2, 1, 2 => 53
  | 1, 0, 1, 0 => 54 | 1, 0, 1, 1 => 55 | 1, 1, 1, 2 => 56
  | 2, 1, 1, 0 => 57 | 2, 1, 1, 1 => 58 | 0, 1, 1, 2 => 59
  | 1, 1, 1, 0 => 60 | 1, 1, 1, 1 => 61 | 2, 1, 1, 2 => 62
  | 2, 2, 1, 0 => 63 | 2, 2, 1, 1 => 64 | 2, 0, 1, 2 => 65
  | 0, 0, 1, 0 => 66 | 0, 0, 2, 1 => 67 | 0, 1, 2, 2 => 68
  | 1, 1, 2, 0 => 69 | 1, 1, 2, 1 => 70 | 2, 1, 2, 2 => 71
  | 0, 1, 2, 0 => 72 | 0, 2, 2, 1 => 73 | 1, 2, 2, 2 => 74
  | 2, 2, 2, 0 => 75 | 2, 2, 2, 1 => 76 | 0, 2, 2, 2 => 77
  | 0, 0, 2, 0 => 78 | 0, 0, 0, 1 => 79 | 0, 0, 0, 2 => 80
  | _, _, _, _ => 0

private theorem m3CycleIndex_m3CycleCoords :
    ∀ r : ZMod 81, m3CycleIndex (m3CycleCoords r) = r := by
  decide

private theorem m3StepCoords_m3CycleCoords :
    ∀ r : ZMod 81, m3StepCoords (m3CycleCoords r) = m3CycleCoords (r + 1) := by
  decide

/-- The 81 points $\alpha_0, \dots, \alpha_{80} \in A_3$ of Table 3 are pairwise distinct
(`d5_odd.tex:1180-1181`). -/
theorem m3CyclePoint_injective : Function.Injective m3CyclePoint := by
  intro r₁ r₂ h
  have h0 : (m3CycleCoords r₁).1 = (m3CycleCoords r₂).1 := by
    simpa [m3CyclePoint_apply, rootFlatOfFour_coe] using congrArg (fun w : RootFlat 3 ↦ w.1 0) h
  have h1 : (m3CycleCoords r₁).2.1 = (m3CycleCoords r₂).2.1 := by
    simpa [m3CyclePoint_apply, rootFlatOfFour_coe] using congrArg (fun w : RootFlat 3 ↦ w.1 1) h
  have h2 : (m3CycleCoords r₁).2.2.1 = (m3CycleCoords r₂).2.2.1 := by
    simpa [m3CyclePoint_apply, rootFlatOfFour_coe] using congrArg (fun w : RootFlat 3 ↦ w.1 2) h
  have h3 : (m3CycleCoords r₁).2.2.2 = (m3CycleCoords r₂).2.2.2 := by
    simpa [m3CyclePoint_apply, rootFlatOfFour_coe] using congrArg (fun w : RootFlat 3 ↦ w.1 3) h
  have hcoords : m3CycleCoords r₁ = m3CycleCoords r₂ :=
    Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
  have hidx := congrArg m3CycleIndex hcoords
  rwa [m3CycleIndex_m3CycleCoords, m3CycleIndex_m3CycleCoords] at hidx

/-- The explicit 81-cycle identity $G(\alpha_r) = \alpha_{r+1}$ for all $r \in \mathbb{Z}_{81}$
(`d5_odd.tex:1166-1169`). -/
theorem normalizedReturnG_m3CyclePoint (r : ZMod 81) :
    normalizedReturnG 3 (m3CyclePoint r) = m3CyclePoint (r + 1) := by
  rw [m3CyclePoint_apply, normalizedReturnG_three_rootFlatOfFour,
    m3StepCoords_m3CycleCoords r, ← m3CyclePoint_apply]

private lemma zmodEquivCast_add_one {a b : ℕ} (h : a = b) (r : ZMod a) :
    Equiv.cast (congrArg ZMod h) (r + 1) = Equiv.cast (congrArg ZMod h) r + 1 := by
  subst h
  rfl

/-- For $m = 3$, the normalized return map $G$ is a single 81-cycle on $A_3$
(`d5_odd.tex:897-898, 1181-1182`). -/
theorem isSingleCycle_normalizedReturnG_three :
    IsSingleCycle (normalizedReturnG 3) := by
  have hcard : Fintype.card (RootFlat 3) = 81 := by
    rw [card_rootFlat]
    norm_num
  have hbij : Function.Bijective m3CyclePoint := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨m3CyclePoint_injective, by rw [ZMod.card, hcard]⟩
  have : NeZero (Fintype.card (RootFlat 3)) := by
    rw [hcard]; exact ⟨by decide⟩
  let castEquiv : ZMod (Fintype.card (RootFlat 3)) ≃ ZMod 81 :=
    Equiv.cast (congrArg ZMod hcard)
  rw [isSingleCycle_iff]
  refine ⟨inferInstance, castEquiv.trans (Equiv.ofBijective m3CyclePoint hbij), fun r ↦ ?_⟩
  simp only [Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [zmodEquivCast_add_one hcard r]
  exact normalizedReturnG_m3CyclePoint (castEquiv r)

/-- Lemma `lem:m3certificate` (`d5_odd.tex:887-901`): for the schedule $(\mathrm{Sch}_3)$, every
color return $R_c$ is a single 81-cycle on $A_3$. -/
theorem m3_finite_return_certificate (c : ZMod 5) :
    IsSingleCycle (colorReturnMap 3 c) :=
  (isSingleCycle_colorReturnMap_iff_normalizedReturnG 3 le_rfl c).mpr
    isSingleCycle_normalizedReturnG_three

end Papers.arxiv_2604_27140
