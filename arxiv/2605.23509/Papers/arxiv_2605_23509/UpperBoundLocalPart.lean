module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23509.UpperBoundLocal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local `QueryTree` Simulation of `findr`, `globpartPart`, and Small-Graph BFS

Building on `UpperBoundLocal.lean`, this module constructs the full local `OnlyDiscovered`
`QueryTree` partition algorithms in the `General-Label-Model`:

- `isViableTree`, `findrPhaseTree`, `findrPrefixTree`: iterative phase-threshold recovery computing
  exact `globpartK`.
- `localReachStep` and `globpartTree`: exact local simulation of `globpartPart` in bounded query
  depth `globpartTreeDepth d M M' ℓ Lk hBar mSamp` (independent of `n` and `N`).
- `smallGraphBFSTree`: deterministic exact connected-component BFS for small graphs (`n ≤ K`).
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph

public section

/-! ### 1. Iterative Phase Threshold Recovery (`findrPrefixTree`) -/

private theorem onlyDiscoveredWith_imp {n d N : ℕ} {α : Type*}
    {P Q : Finset (Fin N) → α → Prop} (hPQ : ∀ s a, P s a → Q s a) :
    ∀ {q : ℕ} {known : Finset (Fin N)} {t : QueryTree n d N α q},
      OnlyDiscoveredWith P known t → OnlyDiscoveredWith Q known t
  | _, _, .ret _, h => hPQ _ _ h
  | _, _, .labelQuery _ _, h => fun y => onlyDiscoveredWith_imp hPQ (h y)
  | _, _, .nbrQuery _ _ _, h => ⟨h.1, fun o => onlyDiscoveredWith_imp hPQ (h.2 o)⟩

/-- Query depth of testing `(F_m, 2 ^ q)`-viability of one sampled vertex. -/
abbrev viableCheckDepth (d M M' ℓ hBar : ℕ) : ℕ :=
  ℓ * (clusterDepth d M ℓ + M * freeBeforeKeyDepth d M M' ℓ hBar)

/-- Real-cast expansion of `viableCheckDepth`. -/
theorem viableCheckDepth_cast (d M M' ℓ hBar : ℕ) :
    (viableCheckDepth d M M' ℓ hBar : ℝ) =
      (ℓ : ℝ) * ((clusterDepth d M ℓ : ℝ) +
        (M : ℝ) * (freeBeforeKeyDepth d M M' ℓ hBar : ℝ)) := by
  change ((ℓ * (clusterDepth d M ℓ + M * freeBeforeKeyDepth d M M' ℓ hBar) : ℕ) : ℝ) = _
  rw [Nat.cast_mul]; congr 1; rw [Nat.cast_add]; congr 1; exact Nat.cast_mul _ _

/-- Explicit `OnlyDiscovered` `QueryTree` deciding `IsViable ... F_m k v` from `x = L v`. -/
noncomputable def isViableTree {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ hBar : ℕ)
    (c_t c_f : ℝ) (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (kSeq : Fin hBar → ℕ) (m : ℕ) (k : ℕ) (x : Fin N) :
    QueryTree n d N Bool (viableCheckDepth d M M' ℓ hBar) :=
  (foldListTree (clusterDepth d M ℓ + M * freeBeforeKeyDepth d M M' ℓ hBar)
    (fun t : Fin ℓ =>
      (clusterTree ρ φ M ℓ x (t.1 + 1) (Nat.succ_le_of_lt t.2) k).bind fun C =>
        (foldListTree (freeBeforeKeyDepth d M M' ℓ hBar)
          (fun y => isFreeBeforeKeyTree ρ ρ' φ M M' ℓ hBar H T kSeq (m * N) y)
          (fun _ b acc => (if b then 1 else 0) + acc) (0 : ℕ) M C.toList).map fun (cnt : ℕ) =>
            decide (c_f * (k : ℝ) ≤ (cnt : ℝ)))
    (fun _ b acc => (if b then 1 else 0) + acc) (0 : ℕ) ℓ (List.finRange ℓ)).map fun (goodT : ℕ) =>
      decide (c_t * (ℓ : ℝ) ≤ (goodT : ℝ))

private theorem isViableTree_onlyDiscoveredWith {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ hBar : ℕ)
    (c_t c_f : ℝ) (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (kSeq : Fin hBar → ℕ) (m k : ℕ) (x : Fin N) (known : Finset (Fin N)) (hx : x ∈ known) :
    OnlyDiscoveredWith (fun disc _ => known ⊆ disc) known
      (isViableTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar c_t c_f H T kSeq m k x) := by
  unfold isViableTree
  refine onlyDiscoveredWith_map (P := fun disc _ => known ⊆ disc ∧ True)
    (Q := fun disc _ => known ⊆ disc) (fun disc _ h => h.1) ?_
  refine foldListTree_onlyDiscoveredWith _ _ _ _ (fun _ _ _ => True) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ => trivial) ℓ (List.finRange ℓ) known ?_
  intro t _ s hks
  refine onlyDiscoveredWith_bind (clusterTree_onlyDiscoveredWith ρ φ M ℓ x _ _ k s (hks hx)) ?_
  intro s₁ C _ ⟨hss₁, hC⟩
  refine onlyDiscoveredWith_map (P := fun disc _ => s₁ ⊆ disc ∧ True)
    (Q := fun disc _ => s ⊆ disc ∧ True) (fun disc _ h => ⟨hss₁.trans h.1, trivial⟩) ?_
  refine foldListTree_onlyDiscoveredWith _ _ _ _ (fun _ _ _ => True) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ => trivial) M C.toList s₁ ?_
  intro y hy s₂ hs₂
  exact onlyDiscoveredWith_imp (fun disc _ hsub => ⟨hsub, trivial⟩)
    (isFreeBeforeKeyTree_onlyDiscoveredWith ρ ρ' φ M M' ℓ hBar H T kSeq (m * N) y s₂
      (hs₂ (hC (Finset.mem_toList.mp hy))))

private theorem isViableTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] (hd : 1 ≤ d) {ρ ρ' φ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 2)
    (hρ' : 0 < ρ') (hφ : 0 ≤ φ) (M M' : ℕ) (hM : 1 ≤ M) (hM_rho : (1 : ℝ) / ρ ≤ (M : ℝ))
    (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hρ'_le : ρ' ≤ ρ ^ 2 / (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (c_t c_f c_v : ℝ) (Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n)
    (kSeq : Fin hBar → ℕ) {m : ℕ} (hm : m ≤ hBar)
    (hkSeq : ∀ h : Fin hBar, h.1 < m →
      kSeq h = globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h)
    (k : ℕ) (v : Fin n) :
    ((isViableTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar c_t c_f H T kSeq m k
        (inst.label v)).eval inst = true) ↔
      IsViable inst.graph d ρ φ inst.label c_t c_f ℓ
        (globpartFree inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 m) k v := by
  classical
  have hkSeq_key : ∀ h : Fin hBar, h.1 * N < m * N →
      kSeq h = globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h := by
    intro h hlt
    apply hkSeq h
    by_contra hge
    have h1 : m * N ≤ h.1 * N := Nat.mul_le_mul_right N (by omega)
    omega
  have hdeg : ∀ w : Fin n, inst.graph.degree w ≤ d := fun w => inst.degree_le w
  unfold isViableTree
  simp only [QueryTree.eval_map]
  rw [foldListTree_eval inst _ _ _ _ ℓ (List.finRange ℓ) (by simp), foldr_count_eq]
  have hstep_eq : ∀ t : Fin ℓ,
      ((clusterTree (n := n) (d := d) ρ φ M ℓ (inst.label v) (t.1 + 1)
          (Nat.succ_le_of_lt t.2) k).bind fun C =>
        (foldListTree (freeBeforeKeyDepth d M M' ℓ hBar)
          (fun y => isFreeBeforeKeyTree ρ ρ' φ M M' ℓ hBar H T kSeq (m * N) y)
          (fun _ b acc => (if b then 1 else 0) + acc) (0 : ℕ) M C.toList).map fun (cnt : ℕ) =>
            decide (c_f * (k : ℝ) ≤ (cnt : ℝ))).eval inst =
      decide (c_f * (k : ℝ) ≤
        (#(cluster inst.graph d ρ φ inst.label v (t.1 + 1) k ∩
          globpartFree inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 m) : ℝ)) := by
    intro t
    simp only [QueryTree.eval_bind, QueryTree.eval_map]
    set C := cluster inst.graph d ρ φ inst.label v (t.1 + 1) k
    have hC_eval :
        (clusterTree (n := n) (d := d) ρ φ M ℓ (inst.label v) (t.1 + 1)
          (Nat.succ_le_of_lt t.2) k).eval inst = C.image inst.label :=
      clusterTree_eval inst hd hρ φ M hM hM_rho ℓ v (t.1 + 1) (Nat.succ_le_of_lt t.2) k
    rw [hC_eval]
    have hC_len : (C.image inst.label).toList.length ≤ M := by
      rw [Finset.length_toList, Finset.card_image_of_injective _ inst.label.injective]
      have hsub := (cluster_spec inst.graph hd (le_of_lt hρ) hφ inst.label v (t.1 + 1) k).2.2
      have hle := card_truncSupp_mul_le inst.graph hd hdeg hρ (Nat.succ_pos t.1) v
      have hdiv : (#(truncSupp inst.graph d ρ (t.1 + 1) v) : ℝ) ≤ (M : ℝ) :=
        ((le_div_iff₀ hρ).mpr hle).trans hM_rho
      have hMle : #(truncSupp inst.graph d ρ (t.1 + 1) v) ≤ M := by exact_mod_cast hdiv
      exact (Finset.card_le_card hsub).trans hMle
    rw [foldListTree_eval inst _ _ _ _ M (C.image inst.label).toList hC_len, foldr_count_eq]
    have hcnt_eq :
        (((C.image inst.label).toList).filter fun y =>
          (isFreeBeforeKeyTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar H T kSeq (m * N) y).eval
            inst).length =
        #(C ∩ globpartFree inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 m) := by
      have hnd : (((C.image inst.label).toList).filter fun y =>
          (isFreeBeforeKeyTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar H T kSeq (m * N) y).eval
            inst).Nodup :=
        (Finset.nodup_toList _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hset :
          (((C.image inst.label).toList).filter fun y =>
            (isFreeBeforeKeyTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar H T kSeq (m * N) y).eval
              inst).toFinset =
          (C ∩ globpartFree inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 m).image
            inst.label := by
        ext y
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, mem_image, mem_inter]
        constructor
        · rintro ⟨⟨w, hwC, rfl⟩, hfree⟩
          refine ⟨w, ⟨hwC, ?_⟩, rfl⟩
          rw [globpartFree_eq_globpartFreeBeforeKey inst.graph d ρ φ inst.label c_t c_f c_v
            ℓ Lk hBar mSamp H T S2 hm]
          exact (isFreeBeforeKeyTree_eval inst hd hρ hρ_lt hρ' hφ M M' hM hM_rho hM' hM'_rho hℓ
            hρ'_le c_t c_f c_v Lk hBar mSamp H T S2 kSeq (m * N) hkSeq_key w).mp hfree
        · rintro ⟨w, ⟨hwC, hwF⟩, rfl⟩
          refine ⟨⟨w, hwC, rfl⟩, ?_⟩
          rw [globpartFree_eq_globpartFreeBeforeKey inst.graph d ρ φ inst.label c_t c_f c_v
            ℓ Lk hBar mSamp H T S2 hm] at hwF
          exact (isFreeBeforeKeyTree_eval inst hd hρ hρ_lt hρ' hφ M M' hM hM_rho hM' hM'_rho hℓ
            hρ'_le c_t c_f c_v Lk hBar mSamp H T S2 kSeq (m * N) hkSeq_key w).mpr hwF
      rw [hset, Finset.card_image_of_injective _ inst.label.injective]
    rw [hcnt_eq]
  have hlen_eq :
      ((List.finRange ℓ).filter fun t : Fin ℓ =>
        ((clusterTree (n := n) (d := d) ρ φ M ℓ (inst.label v) (t.1 + 1)
            (Nat.succ_le_of_lt t.2) k).bind fun C =>
          (foldListTree (freeBeforeKeyDepth d M M' ℓ hBar)
            (fun y => isFreeBeforeKeyTree ρ ρ' φ M M' ℓ hBar H T kSeq (m * N) y)
            (fun _ b acc => (if b then 1 else 0) + acc) (0 : ℕ) M C.toList).map fun (cnt : ℕ) =>
              decide (c_f * (k : ℝ) ≤ (cnt : ℝ))).eval inst).length =
      #((univ : Finset (Fin ℓ)).filter fun t =>
        c_f * (k : ℝ) ≤
          (#(cluster inst.graph d ρ φ inst.label v (t.1 + 1) k ∩
            globpartFree inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 m) :
            ℝ)) := by
    have hnd : ((List.finRange ℓ).filter fun t : Fin ℓ =>
        ((clusterTree (n := n) (d := d) ρ φ M ℓ (inst.label v) (t.1 + 1)
            (Nat.succ_le_of_lt t.2) k).bind fun C =>
          (foldListTree (freeBeforeKeyDepth d M M' ℓ hBar)
            (fun y => isFreeBeforeKeyTree ρ ρ' φ M M' ℓ hBar H T kSeq (m * N) y)
            (fun _ b acc => (if b then 1 else 0) + acc) (0 : ℕ) M C.toList).map fun (cnt : ℕ) =>
              decide (c_f * (k : ℝ) ≤ (cnt : ℝ))).eval inst).Nodup :=
      (List.nodup_finRange ℓ).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext t
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, mem_filter,
      mem_univ, hstep_eq t, decide_eq_true_eq]
  rw [hlen_eq, decide_eq_true_eq]
  rfl

/-- Query depth of one phase of `findrTree`. -/
abbrev findrPhaseDepth (d M M' ℓ Lk hBar mSamp : ℕ) : ℕ :=
  Lk * (mSamp * (1 + viableCheckDepth d M M' ℓ hBar))

/-- Real-cast expansion of `findrPhaseDepth`. -/
theorem findrPhaseDepth_cast (d M M' ℓ Lk hBar mSamp : ℕ) :
    (findrPhaseDepth d M M' ℓ Lk hBar mSamp : ℝ) =
      (Lk : ℝ) * ((mSamp : ℝ) * (1 + (viableCheckDepth d M M' ℓ hBar : ℝ))) := by
  change ((Lk * (mSamp * (1 + viableCheckDepth d M M' ℓ hBar)) : ℕ) : ℝ) = _
  rw [Nat.cast_mul]; congr 1; rw [Nat.cast_mul]; congr 1; rw [Nat.cast_add, Nat.cast_one]

/-- Explicit `OnlyDiscovered` `QueryTree` computing `findrPhase ... F_m (S2 h)` using label queries
for the `mSamp` vertex samples. -/
noncomputable def findrPhaseTree {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ Lk hBar mSamp : ℕ)
    (c_t c_f c_v : ℝ) (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (kSeq : Fin hBar → ℕ) (m : ℕ) (samples : Fin mSamp → Fin n) :
    QueryTree n d N ℕ (findrPhaseDepth d M M' ℓ Lk hBar mSamp) :=
  (foldListTree (mSamp * (1 + viableCheckDepth d M M' ℓ hBar))
    (fun q : Fin Lk =>
      (foldListTree (1 + viableCheckDepth d M M' ℓ hBar)
        (fun j : Fin mSamp =>
          QueryTree.castDepth (by omega : viableCheckDepth d M M' ℓ hBar + 1 =
              1 + viableCheckDepth d M M' ℓ hBar) <|
            .labelQuery (samples j) fun x =>
              isViableTree ρ ρ' φ M M' ℓ hBar c_t c_f H T kSeq m (2 ^ q.1) x)
        (fun _ b acc => (if b then 1 else 0) + acc) (0 : ℕ) mSamp (List.finRange mSamp)).map
          fun (cnt : ℕ) => decide ((c_v / 2) * (mSamp : ℝ) ≤ (cnt : ℝ)))
    (fun q good acc => if good then insert q acc else acc) (∅ : Finset (Fin Lk)) Lk
    (List.finRange Lk)).map
    fun goodQ => if hne : goodQ.Nonempty then 2 ^ (goodQ.min' hne).1 else 0

private theorem findrPhaseTree_onlyDiscoveredWith {n d N : ℕ} (ρ ρ' φ : ℝ)
    (M M' ℓ Lk hBar mSamp : ℕ) (c_t c_f c_v : ℝ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (kSeq : Fin hBar → ℕ) (m : ℕ) (samples : Fin mSamp → Fin n)
    (known : Finset (Fin N)) :
    OnlyDiscoveredWith (fun disc _ => known ⊆ disc) known
      (findrPhaseTree (n := n) (d := d) ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T kSeq m
        samples) := by
  unfold findrPhaseTree
  refine onlyDiscoveredWith_map (P := fun disc _ => known ⊆ disc ∧ True)
    (Q := fun disc _ => known ⊆ disc) (fun disc _ h => h.1) ?_
  refine foldListTree_onlyDiscoveredWith _ _ _ _ (fun _ _ _ => True) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ => trivial) Lk (List.finRange Lk) known ?_
  intro q _ s _
  refine onlyDiscoveredWith_map (P := fun disc _ => s ⊆ disc ∧ True)
    (Q := fun disc _ => s ⊆ disc ∧ True) (fun disc _ h => ⟨h.1, trivial⟩) ?_
  refine foldListTree_onlyDiscoveredWith _ _ _ _ (fun _ _ _ => True) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ => trivial) mSamp (List.finRange mSamp) s ?_
  intro j _ s₁ _
  refine onlyDiscoveredWith_castDepth (by omega) ?_
  intro y
  exact onlyDiscoveredWith_imp (fun disc _ hsub => ⟨(subset_insert y s₁).trans hsub, trivial⟩)
    (isViableTree_onlyDiscoveredWith ρ ρ' φ M M' ℓ hBar c_t c_f H T kSeq m (2 ^ q.1) y
      (insert y s₁) (mem_insert_self y s₁))

private theorem findrPhaseTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] (hd : 1 ≤ d) {ρ ρ' φ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 2)
    (hρ' : 0 < ρ') (hφ : 0 ≤ φ) (M M' : ℕ) (hM : 1 ≤ M) (hM_rho : (1 : ℝ) / ρ ≤ (M : ℝ))
    (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hρ'_le : ρ' ≤ ρ ^ 2 / (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (c_t c_f c_v : ℝ) (Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n)
    (kSeq : Fin hBar → ℕ) {m : ℕ} (hm : m ≤ hBar)
    (hkSeq : ∀ h : Fin hBar, h.1 < m →
      kSeq h = globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h)
    (samples : Fin mSamp → Fin n) :
    (findrPhaseTree (n := n) (d := d) ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T kSeq m
        samples).eval inst =
      findrPhase inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk mSamp
        (globpartFree inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 m)
        samples := by
  classical
  set Fm := globpartFree inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 m
  unfold findrPhaseTree
  simp only [QueryTree.eval_map]
  rw [foldListTree_eval inst _ _ _ _ Lk (List.finRange Lk) (by simp)]
  set goodQ : Finset (Fin Lk) := (List.finRange Lk).foldr
    (fun q acc =>
      if ((foldListTree (1 + viableCheckDepth d M M' ℓ hBar)
        (fun j : Fin mSamp =>
          QueryTree.castDepth (by omega : viableCheckDepth d M M' ℓ hBar + 1 =
              1 + viableCheckDepth d M M' ℓ hBar) <|
            .labelQuery (samples j) fun x =>
              isViableTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar c_t c_f H T kSeq m (2 ^ q.1) x)
        (fun _ b acc' => (if b then 1 else 0) + acc') (0 : ℕ) mSamp (List.finRange mSamp)).map
          fun (cnt : ℕ) => decide ((c_v / 2) * (mSamp : ℝ) ≤ (cnt : ℝ))).eval inst then
        insert q acc
      else acc) ∅
  have hQ : ∀ q : Fin Lk, q ∈ goodQ ↔
      (c_v / 2) * (mSamp : ℝ) ≤
        (viableSampleCount inst.graph d ρ φ inst.label c_t c_f ℓ mSamp Fm (2 ^ q.1) samples :
          ℝ) := by
    intro q
    dsimp only [goodQ]
    rw [mem_foldr_filter_insert]
    simp only [List.mem_finRange, true_and, QueryTree.eval_map]
    rw [foldListTree_eval inst _ _ _ _ mSamp (List.finRange mSamp) (by simp), foldr_count_eq,
      decide_eq_true_eq]
    let ViabS : Finset (Fin n) := univ.filter fun v =>
      IsViable inst.graph d ρ φ inst.label c_t c_f ℓ Fm (2 ^ q.1) v
    have hcnt :
        ((List.finRange mSamp).filter fun j : Fin mSamp =>
          (QueryTree.castDepth (by omega : viableCheckDepth d M M' ℓ hBar + 1 =
              1 + viableCheckDepth d M M' ℓ hBar)
            (QueryTree.labelQuery (samples j) fun x =>
              isViableTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar c_t c_f H T kSeq m
                (2 ^ q.1) x)).eval inst).length =
        viableSampleCount inst.graph d ρ φ inst.label c_t c_f ℓ mSamp Fm (2 ^ q.1) samples := by
      have hnd : ((List.finRange mSamp).filter fun j : Fin mSamp =>
          (QueryTree.castDepth (by omega : viableCheckDepth d M M' ℓ hBar + 1 =
              1 + viableCheckDepth d M M' ℓ hBar)
            (QueryTree.labelQuery (samples j) fun x =>
              isViableTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar c_t c_f H T kSeq m
                (2 ^ q.1) x)).eval inst).Nodup := (List.nodup_finRange mSamp).filter _
      rw [← List.toFinset_card_of_nodup hnd,
        viableSampleCount_eq inst.graph d ρ φ inst.label c_t c_f ℓ mSamp Fm (2 ^ q.1) samples
          ViabS (fun v => by simp [ViabS])]
      congr 1; ext j
      simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, mem_filter,
        mem_univ, ViabS, QueryTree.eval_castDepth, QueryTree.eval_labelQuery,
        GeneralLabelInstance.labelQuery_eq]
      exact isViableTree_eval inst hd hρ hρ_lt hρ' hφ M M' hM hM_rho hM' hM'_rho hℓ hρ'_le
        c_t c_f c_v Lk hBar mSamp H T S2 kSeq hm hkSeq (2 ^ q.1) (samples j)
    rw [hcnt]
  exact (findrPhase_eq_of_goodQ inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk mSamp Fm samples
    goodQ hQ).symm

/-- Iterative prefix builder for `findrTree`: computes `globpartK` on all phases `0..m-1`. -/
noncomputable def findrPrefixTree {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ Lk hBar mSamp : ℕ)
    (c_t c_f c_v : ℝ) (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) :
    (m : ℕ) → QueryTree n d N (Fin hBar → ℕ) (m * findrPhaseDepth d M M' ℓ Lk hBar mSamp)
  | 0 => .ret (fun _ => 0)
  | m + 1 =>
      QueryTree.castDepth (by ring :
          m * findrPhaseDepth d M M' ℓ Lk hBar mSamp + findrPhaseDepth d M M' ℓ Lk hBar mSamp =
            (m + 1) * findrPhaseDepth d M M' ℓ Lk hBar mSamp) <|
        (findrPrefixTree ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T S2 m).bind fun kPrev =>
          if hm : m < hBar then
            (findrPhaseTree ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T kPrev m
              (S2 ⟨m, hm⟩)).map fun km h => if h.1 = m then km else kPrev h
          else .ret kPrev

theorem findrPrefixTree_onlyDiscoveredWith {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ Lk hBar mSamp : ℕ)
    (c_t c_f c_v : ℝ) (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) :
    ∀ (m : ℕ) (known : Finset (Fin N)),
      OnlyDiscoveredWith (fun disc _ => known ⊆ disc) known
        (findrPrefixTree (n := n) (d := d) ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T S2 m)
  | 0, _ => Subset.rfl
  | m + 1, known => by
      refine onlyDiscoveredWith_castDepth (by ring) ?_
      refine onlyDiscoveredWith_bind
        (findrPrefixTree_onlyDiscoveredWith ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T S2 m
          known) ?_
      intro s kPrev _ hks
      split_ifs with hm
      · exact onlyDiscoveredWith_map (P := fun disc _ => s ⊆ disc)
          (Q := fun disc _ => known ⊆ disc) (fun disc _ hsd => hks.trans hsd)
          (findrPhaseTree_onlyDiscoveredWith ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T kPrev m
            (S2 ⟨m, hm⟩) s)
      · exact hks

theorem findrPrefixTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] (hd : 1 ≤ d) {ρ ρ' φ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 2)
    (hρ' : 0 < ρ') (hφ : 0 ≤ φ) (M M' : ℕ) (hM : 1 ≤ M) (hM_rho : (1 : ℝ) / ρ ≤ (M : ℝ))
    (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hρ'_le : ρ' ≤ ρ ^ 2 / (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (c_t c_f c_v : ℝ) (Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) :
    ∀ (m : ℕ), m ≤ hBar → ∀ h : Fin hBar, h.1 < m →
      (findrPrefixTree (n := n) (d := d) ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T S2 m).eval
          inst h =
        globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h
  | 0, _, h, hlt => (Nat.not_lt_zero h.1 hlt).elim
  | m + 1, hm, h, hlt => by
      have hm_lt : m < hBar := by omega
      have ih := findrPrefixTree_eval inst hd hρ hρ_lt hρ' hφ M M' hM hM_rho hM' hM'_rho hℓ hρ'_le
        c_t c_f c_v Lk hBar mSamp H T S2 m (by omega)
      simp only [findrPrefixTree, QueryTree.eval_castDepth, QueryTree.eval_bind, hm_lt,
        ↓reduceDIte, QueryTree.eval_map]
      by_cases heq : h.1 = m
      · simp only [heq, ↓reduceIte]
        rw [findrPhaseTree_eval inst hd hρ hρ_lt hρ' hφ M M' hM hM_rho hM' hM'_rho hℓ hρ'_le
          c_t c_f c_v Lk hBar mSamp H T S2 _ (by omega) ih (S2 ⟨m, hm_lt⟩)]
        have hfin : (⟨m, hm_lt⟩ : Fin hBar) = h := Fin.ext heq.symm
        rw [globpartK_eq, hfin, heq]
      · simp only [heq, ↓reduceIte]
        exact ih h (by omega)

/-! ### 2. Local Connected-Component Expansion and Full `globpartTree` -/

/-- One step of local BFS expansion inside `AL` using `nbrMap`. -/
def localReachStep {N : ℕ} (AL : Finset (Fin N)) (nbrMap : Fin N → Finset (Fin N))
    (cur : Finset (Fin N)) : Finset (Fin N) :=
  cur ∪ (cur.biUnion nbrMap ∩ AL)

private theorem localReachStep_iterate_subset {N : ℕ} (AL : Finset (Fin N))
    (nbrMap : Fin N → Finset (Fin N)) (x : Fin N) (hx : x ∈ AL) :
    ∀ k : ℕ, (localReachStep AL nbrMap)^[k] {x} ⊆ AL
  | 0 => singleton_subset_iff.mpr hx
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      exact union_subset (localReachStep_iterate_subset AL nbrMap x hx k) inter_subset_right

private theorem localReachStep_iterate_eval {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : Fin n ↪ Fin N) (A : Finset (Fin n))
    (nbrMap : Fin N → Finset (Fin N))
    (hnbr : ∀ w ∈ A, nbrMap (L w) = (G.neighborFinset w).image L)
    (u : Fin n) (hu : u ∈ A) :
    ∀ (k : ℕ) (w : Fin n),
      L w ∈ (localReachStep (A.image L) nbrMap)^[k] {L u} ↔
        ∃ hw : w ∈ A, ∃ p : (G.induce (A : Set (Fin n))).Walk ⟨u, hu⟩ ⟨w, hw⟩, p.length ≤ k
  | 0, w => by
      simp only [Function.iterate_zero, id_eq, mem_singleton, L.injective.eq_iff]
      constructor
      · rintro rfl; exact ⟨hu, .nil, le_rfl⟩
      · rintro ⟨_, p, hlen⟩
        cases p with
        | nil => rfl
        | cons _ _ => simp at hlen
  | k + 1, w => by
      rw [Function.iterate_succ_apply']
      set cur := (localReachStep (A.image L) nbrMap)^[k] {L u}
      have hcur_mem : L w ∈ localReachStep (A.image L) nbrMap cur ↔
          L w ∈ cur ∨ (∃ y ∈ cur, L w ∈ nbrMap y) ∧ L w ∈ A.image L := by
        simp [localReachStep, mem_union, mem_inter, mem_biUnion]
      rw [hcur_mem]
      constructor
      · rintro (hprev | ⟨⟨y, hy, hwy⟩, hwAL⟩)
        · obtain ⟨hw, p, hlen⟩ := (localReachStep_iterate_eval G L A nbrMap hnbr u hu k w).mp hprev
          exact ⟨hw, p, Nat.le_succ_of_le hlen⟩
        · rcases mem_image.mp hwAL with ⟨w', hw', hweq⟩
          have hww' : w' = w := L.injective hweq
          rcases hww' with rfl
          have hyA : y ∈ A.image L :=
            localReachStep_iterate_subset (A.image L) nbrMap (L u)
              (mem_image.mpr ⟨u, hu, rfl⟩) k hy
          rcases mem_image.mp hyA with ⟨z, hzA, rfl⟩
          obtain ⟨_, p, hlen⟩ :=
            (localReachStep_iterate_eval G L A nbrMap hnbr u hu k z).mp hy
          rw [hnbr z hzA, mem_image] at hwy
          rcases hwy with ⟨w₁, hw₁, hw₁eq⟩
          have hw₁w : w₁ = w' := L.injective hw₁eq
          rcases hw₁w with rfl
          have hadj : (G.induce (A : Set (Fin n))).Adj ⟨z, hzA⟩ ⟨w₁, hw'⟩ :=
            (SimpleGraph.mem_neighborFinset G z w₁).mp hw₁
          refine ⟨hw', p.append (.cons hadj .nil), ?_⟩
          simp [SimpleGraph.Walk.length_append]; omega
      · rintro ⟨hw, p, hlen⟩
        by_cases hle : p.length ≤ k
        · exact Or.inl ((localReachStep_iterate_eval G L A nbrMap hnbr u hu k w).mpr ⟨hw, p, hle⟩)
        · right
          refine ⟨?_, mem_image.mpr ⟨w, hw, rfl⟩⟩
          cases hrev : p.reverse with
          | nil =>
              have hlen0 : p.reverse.length = 0 := by rw [hrev]; rfl
              rw [SimpleGraph.Walk.length_reverse] at hlen0
              omega
          | @cons _ z _ hadj p' =>
              have hlen' : p'.length ≤ k := by
                have hlenS : p.reverse.length = p'.length + 1 := by rw [hrev]; rfl
                rw [SimpleGraph.Walk.length_reverse] at hlenS
                omega
              have hz_in : L z.1 ∈ cur :=
                (localReachStep_iterate_eval G L A nbrMap hnbr u hu k z.1).mpr
                  ⟨z.2, p'.reverse, by simpa using hlen'⟩
              refine ⟨L z.1, hz_in, ?_⟩
              rw [hnbr z.1 z.2, mem_image]
              exact ⟨w, (SimpleGraph.mem_neighborFinset G z.1 w).mpr hadj.symm, rfl⟩

private theorem localReachStep_iterate_mem_iff {n N : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (L : Fin n ↪ Fin N) (A : Finset (Fin n))
    (nbrMap : Fin N → Finset (Fin N))
    (hnbr : ∀ w ∈ A, nbrMap (L w) = (G.neighborFinset w).image L)
    (u : Fin n) (hu : u ∈ A) (M : ℕ) (hM : #A ≤ M) (y : Fin N) :
    y ∈ (localReachStep (A.image L) nbrMap)^[M] {L u} ↔
      ∃ w : Fin n,
        (∃ hw : w ∈ A, (G.induce (A : Set (Fin n))).Reachable ⟨w, hw⟩ ⟨u, hu⟩) ∧ L w = y := by
  classical
  constructor
  · intro hy
    have hyA : y ∈ A.image L :=
      localReachStep_iterate_subset (A.image L) nbrMap (L u) (mem_image.mpr ⟨u, hu, rfl⟩) M hy
    rcases mem_image.mp hyA with ⟨w, _, rfl⟩
    obtain ⟨hw, p, _⟩ := (localReachStep_iterate_eval G L A nbrMap hnbr u hu M w).mp hy
    exact ⟨w, ⟨hw, ⟨p.reverse⟩⟩, rfl⟩
  · rintro ⟨w, ⟨hwA, hreach⟩, rfl⟩
    obtain ⟨q⟩ := hreach.symm
    let p := q.toPath
    have hlen_le : p.1.length ≤ M := by
      have hnd : p.1.support.Nodup := p.2.support_nodup
      have hcard_supp : p.1.support.length ≤ Fintype.card (A : Set (Fin n)) := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_univ _
      rw [SimpleGraph.Walk.length_support] at hcard_supp
      simp only [Finset.coe_sort_coe, Fintype.card_coe] at hcard_supp
      omega
    exact (localReachStep_iterate_eval G L A nbrMap hnbr u hu M w).mpr ⟨hwA, p.1, hlen_le⟩

/-- Combine two optional `(key, cluster)` pairs by keeping the smaller key. -/
def minKeyCluster {N : ℕ} :
    Option (ℕ × Finset (Fin N)) → Option (ℕ × Finset (Fin N)) → Option (ℕ × Finset (Fin N))
  | none, acc => acc
  | some p, none => some p
  | some p, some q => if p.1 < q.1 then some p else some q

private theorem foldr_minKeyCluster_spec {N : ℕ} {β : Type*}
    (f : β → Option (ℕ × Finset (Fin N))) :
    ∀ (xs : List β),
      match xs.foldr (fun a acc => minKeyCluster (f a) acc) none with
      | none => ∀ a ∈ xs, f a = none
      | some p =>
          (∃ a ∈ xs, f a = some p) ∧
          (∀ a ∈ xs, ∀ q, f a = some q → p.1 ≤ q.1)
  | [] => fun _ h => by cases h
  | a :: as => by
      have ih := foldr_minKeyCluster_spec f as
      simp only [List.foldr_cons]
      cases hfa : f a with
      | none =>
          cases hrest : as.foldr (fun x acc => minKeyCluster (f x) acc) none with
          | none =>
              rw [hrest] at ih
              intro b hb
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact hfa
              · exact ih b hb'
          | some q =>
              rw [hrest] at ih
              refine ⟨?_, ?_⟩
              · rcases ih.1 with ⟨b, hb, hfb⟩
                exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩
              · intro b hb r hfr
                rcases List.mem_cons.mp hb with rfl | hb'
                · rw [hfa] at hfr; cases hfr
                · exact ih.2 b hb' r hfr
      | some p =>
          cases hrest : as.foldr (fun x acc => minKeyCluster (f x) acc) none with
          | none =>
              rw [hrest] at ih
              simp only [minKeyCluster]
              refine ⟨⟨a, List.mem_cons_self .., hfa⟩, ?_⟩
              intro b hb r hfr
              rcases List.mem_cons.mp hb with rfl | hb'
              · rw [hfa] at hfr; cases hfr; exact le_rfl
              · rw [ih b hb'] at hfr; cases hfr
          | some q =>
              rw [hrest] at ih
              simp only [minKeyCluster]
              split_ifs with hlt
              · refine ⟨⟨a, List.mem_cons_self .., hfa⟩, ?_⟩
                intro b hb r hfr
                rcases List.mem_cons.mp hb with rfl | hb'
                · rw [hfa] at hfr; cases hfr; exact le_rfl
                · exact (le_of_lt hlt).trans (ih.2 b hb' r hfr)
              · refine ⟨?_, ?_⟩
                · rcases ih.1 with ⟨b, hb, hfb⟩
                  exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩
                · intro b hb r hfr
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · rw [hfa] at hfr; cases hfr; omega
                  · exact ih.2 b hb' r hfr

/-- Total query depth of `globpartTree` (independent of `n` and `N`). -/
abbrev globpartTreeDepth (d M M' ℓ Lk hBar mSamp : ℕ) : ℕ :=
  hBar * findrPhaseDepth d M M' ℓ Lk hBar mSamp +
    (findIBDepth d M' ℓ +
      (((ℓ + 1) * M') * (hBar * clusterDepth d M ℓ) +
        (M * freeBeforeKeyDepth d M M' ℓ hBar + M * d)))

/-- Real-cast expansion of `globpartTreeDepth`. -/
theorem globpartTreeDepth_cast (d M M' ℓ Lk hBar mSamp : ℕ) :
    (globpartTreeDepth d M M' ℓ Lk hBar mSamp : ℝ) =
      (hBar : ℝ) * (findrPhaseDepth d M M' ℓ Lk hBar mSamp : ℝ) +
        (findIBDepth d M' ℓ : ℝ) +
        ((ℓ : ℝ) + 1) * (M' : ℝ) * ((hBar : ℝ) * (clusterDepth d M ℓ : ℝ)) +
        (M : ℝ) * (freeBeforeKeyDepth d M M' ℓ hBar : ℝ) + (M : ℝ) * (d : ℝ) := by
  set t1 := findrPhaseDepth d M M' ℓ Lk hBar mSamp
  set t2 := findIBDepth d M' ℓ
  set t3 := clusterDepth d M ℓ
  set t4 := freeBeforeKeyDepth d M M' ℓ hBar
  change ((hBar * t1 + (t2 + (((ℓ + 1) * M') * (hBar * t3) + (M * t4 + M * d))) : ℕ) : ℝ) = _
  push_cast
  ring

/-- Explicit `OnlyDiscovered` `QueryTree` locally simulating `globpartPart` in the
`General-Label-Model` using `globpartTreeDepth d M M' ℓ Lk hBar mSamp` queries. -/
noncomputable def globpartTree {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ Lk hBar mSamp : ℕ)
    (c_t c_f c_v : ℝ) (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (x : Fin N) :
    QueryTree n d N (Finset (Fin N)) (globpartTreeDepth d M M' ℓ Lk hBar mSamp) :=
  (findrPrefixTree ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T S2 hBar).bind fun kSeq =>
    (findIBTree ρ' M' ℓ x).bind fun ib =>
      (foldListTree (hBar * clusterDepth d M ℓ)
        (fun x' : Fin N =>
          foldListTree (clusterDepth d M ℓ)
            (fun h : Fin hBar =>
              if H h x' = true then
                (clusterTree ρ φ M ℓ x' ((T h x').1 + 1) (Nat.succ_le_of_lt (T h x').2)
                  (kSeq h)).map fun C => if x ∈ C then some (h.1 * N + x'.1, C) else none
              else .ret none)
            (fun _ o acc => minKeyCluster o acc) none hBar (List.finRange hBar))
        (fun _ o acc => minKeyCluster o acc) none ((ℓ + 1) * M') ib.toList).bind fun best =>
          match best with
          | none => .ret {x}
          | some (kMin, CStar) =>
              (foldListTree (freeBeforeKeyDepth d M M' ℓ hBar)
                (fun y => isFreeBeforeKeyTree ρ ρ' φ M M' ℓ hBar H T kSeq kMin y)
                (fun y b acc => if b then insert y acc else acc) ∅ M CStar.toList).bind fun AStar =>
                (queryNeighborhoodList M AStar.toList).map fun nbrMap =>
                  if x ∈ AStar then (localReachStep AStar nbrMap)^[M] {x} else {x}

theorem globpartTree_onlyDiscovered {n d N : ℕ} (ρ ρ' φ : ℝ) (M M' ℓ Lk hBar mSamp : ℕ)
    (c_t c_f c_v : ℝ) (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (x : Fin N) :
    (globpartTree (n := n) (d := d) ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T S2
      x).OnlyDiscovered {x} := by
  apply onlyDiscoveredWith_to_onlyDiscovered (P := fun _ _ => True)
  unfold globpartTree
  refine onlyDiscoveredWith_bind
    (findrPrefixTree_onlyDiscoveredWith ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T S2 hBar {x}) ?_
  intro s₁ kSeq _ hxs₁
  refine onlyDiscoveredWith_bind
    (findIBTree_onlyDiscoveredWith ρ' M' ℓ x s₁ (hxs₁ (mem_singleton_self x))) ?_
  intro s₂ ib _ ⟨_, hib⟩
  have hcomb : ∀ {u₁ u₂ : Finset (Fin N)} {o₁ o₂ : Option (ℕ × Finset (Fin N))},
      u₁ ⊆ u₂ → (∀ p : ℕ × Finset (Fin N), o₁ = some p → p.2 ⊆ u₁) →
      (∀ p : ℕ × Finset (Fin N), o₂ = some p → p.2 ⊆ u₂) →
      ∀ p : ℕ × Finset (Fin N), minKeyCluster o₁ o₂ = some p → p.2 ⊆ u₂ := by
    intro u₁ u₂ o₁ o₂ hu ho₁ ho₂ p hp
    cases o₁ with
    | none => exact ho₂ p hp
    | some p₁ =>
        cases o₂ with
        | none =>
            simp only [minKeyCluster, Option.some.injEq] at hp
            subst hp; exact (ho₁ p₁ rfl).trans hu
        | some p₂ =>
            simp only [minKeyCluster] at hp
            split_ifs at hp
            · rcases Option.some.inj hp with rfl; exact (ho₁ p₁ rfl).trans hu
            · rcases Option.some.inj hp with rfl; exact ho₂ p₂ rfl
  refine onlyDiscoveredWith_bind
    (foldListTree_onlyDiscoveredWith (hBar * clusterDepth d M ℓ)
      (fun x' : Fin N =>
        foldListTree (clusterDepth d M ℓ)
          (fun h : Fin hBar =>
            if H h x' = true then
              (clusterTree (n := n) (d := d) ρ φ M ℓ x' ((T h x').1 + 1)
                (Nat.succ_le_of_lt (T h x').2) (kSeq h)).map
                  fun C => if x ∈ C then some (h.1 * N + x'.1, C) else none
            else .ret none)
          (fun _ o acc => minKeyCluster o acc) none hBar (List.finRange hBar))
      (fun _ o acc => minKeyCluster o acc) none
      (fun disc _ o => ∀ p : ℕ × Finset (Fin N), o = some p → p.2 ⊆ disc)
      (fun disc acc => ∀ p : ℕ × Finset (Fin N), acc = some p → p.2 ⊆ disc)
      (fun _ _ h => by cases h)
      (fun hsd hb hacc => hcomb hsd hb hacc)
      ((ℓ + 1) * M') ib.toList s₂ (fun x' hx' s₃ hs₂₃ =>
        foldListTree_onlyDiscoveredWith (clusterDepth d M ℓ) _
          (fun _ o acc => minKeyCluster o acc) none
          (fun disc _ o => ∀ p : ℕ × Finset (Fin N), o = some p → p.2 ⊆ disc)
          (fun disc acc => ∀ p : ℕ × Finset (Fin N), acc = some p → p.2 ⊆ disc)
          (fun _ _ h => by cases h)
          (fun hsd hb hacc => hcomb hsd hb hacc)
          hBar (List.finRange hBar) s₃ fun h _ s₄ hs₃₄ => by
            split_ifs
            · refine onlyDiscoveredWith_map (P := fun disc C => s₄ ⊆ disc ∧ C ⊆ disc)
                (Q := fun disc o => s₄ ⊆ disc ∧ ∀ p : ℕ × Finset (Fin N), o = some p → p.2 ⊆ disc)
                (fun disc C hC => ⟨hC.1, fun p hp => ?_⟩)
                (clusterTree_onlyDiscoveredWith ρ φ M ℓ x' _ _ (kSeq h) s₄
                  (hs₃₄ (hs₂₃ (hib (Finset.mem_toList.mp hx')))))
              split_ifs at hp with hxC
              rcases Option.some.inj hp with rfl; exact hC.2
            · exact ⟨Subset.rfl, fun _ h => by cases h⟩)) ?_
  intro s₃ best _ ⟨_, hbest⟩
  cases best with
  | none => trivial
  | some p =>
      rcases p with ⟨kMin, CStar⟩
      have hCStar : CStar ⊆ s₃ := hbest (kMin, CStar) rfl
      refine onlyDiscoveredWith_bind
        (foldListTree_onlyDiscoveredWith (freeBeforeKeyDepth d M M' ℓ hBar)
          (fun y => isFreeBeforeKeyTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar H T kSeq kMin y)
          (fun y b acc => if b then insert y acc else acc) (∅ : Finset (Fin N))
          (fun disc y _ => y ∈ disc) (fun disc A => A ⊆ disc)
          (fun _ => empty_subset _)
          (fun hsd hy hacc => by
            split_ifs
            · exact insert_subset (hsd hy) hacc
            · exact hacc)
          M CStar.toList s₃ ?_) ?_
      · intro y hy s₄ hs₃₄
        exact onlyDiscoveredWith_imp
          (fun disc _ hsub => ⟨hsub, hsub (hs₃₄ (hCStar (Finset.mem_toList.mp hy)))⟩)
          (isFreeBeforeKeyTree_onlyDiscoveredWith ρ ρ' φ M M' ℓ hBar H T kSeq kMin y s₄
            (hs₃₄ (hCStar (Finset.mem_toList.mp hy))))
      · intro s₄ AStar _ ⟨_, hAStar⟩
        exact onlyDiscoveredWith_map (P := fun disc nbrMap => s₄ ⊆ disc ∧ ∀ y, nbrMap y ⊆ disc)
          (Q := fun _ _ => True) (fun _ _ _ => trivial)
          (queryNeighborhoodList_onlyDiscoveredWith M AStar.toList s₄
            fun y hy => hAStar (Finset.mem_toList.mp hy))

/-- Exact evaluation theorem for `globpartTree`: on any `GeneralLabelInstance n d N` satisfying the
diffusion cap hypotheses, `(globpartTree ... (inst.label u)).eval inst` equals
`(globpartPart ... u).image inst.label`. -/
theorem globpartTree_eval {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    [DecidableRel inst.graph.Adj] (hd : 1 ≤ d) {ρ ρ' φ : ℝ} (hρ : 0 < ρ) (hρ_lt : ρ < 1 / 2)
    (hρ' : 0 < ρ') (hφ : 0 ≤ φ) (M M' : ℕ) (hM : 1 ≤ M) (hM_rho : (1 : ℝ) / ρ ≤ (M : ℝ))
    (hM' : 1 ≤ M') (hM'_rho : (1 : ℝ) / ρ' ≤ (M' : ℝ)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hρ'_le : ρ' ≤ ρ ^ 2 / (2 * (ℓ : ℝ) * ((ℓ : ℝ) + 1)))
    (c_t c_f c_v : ℝ) (Lk hBar mSamp : ℕ)
    (H : Fin hBar → Fin N → Bool) (T : Fin hBar → Fin N → Fin ℓ)
    (S2 : Fin hBar → Fin mSamp → Fin n) (u : Fin n) :
    (globpartTree (n := n) (d := d) ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v H T S2
        (inst.label u)).eval inst =
      (globpartPart inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 u).image
        inst.label := by
  classical
  have hdeg : ∀ w : Fin n, inst.graph.degree w ≤ d := fun w => inst.degree_le w
  unfold globpartTree
  simp only [QueryTree.eval_bind]
  set kSeq := (findrPrefixTree (n := n) (d := d) ρ ρ' φ M M' ℓ Lk hBar mSamp c_t c_f c_v
    H T S2 hBar).eval inst
  have hkSeq : ∀ h : Fin hBar,
      kSeq h = globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h :=
    fun h => findrPrefixTree_eval inst hd hρ hρ_lt hρ' hφ M M' hM hM_rho hM' hM'_rho hℓ hρ'_le
      c_t c_f c_v Lk hBar mSamp H T S2 hBar le_rfl h h.2
  set ib := (findIBTree (n := n) (d := d) ρ' M' ℓ (inst.label u)).eval inst
  have hib_len : ib.toList.length ≤ (ℓ + 1) * M' := by
    rw [Finset.length_toList]
    exact findIBTree_eval_card_le inst hd hρ' M' hM' hM'_rho ℓ u
  have hib_sub : ib ⊆ univ.image inst.label :=
    findIBTree_eval_subset_labels inst hd hρ' M' hM' hM'_rho ℓ u
  have hib_sup : (inverseBall inst.graph d ρ ℓ u).image inst.label ⊆ ib :=
    inverseBall_image_subset_findIBTree_eval inst hd hρ hρ_lt hρ' M' hM' hM'_rho hℓ hρ'_le u
  let innerEval : Fin N → Fin hBar → Option (ℕ × Finset (Fin N)) := fun x' h =>
    if H h x' = true then
      let C := (clusterTree (n := n) (d := d) ρ φ M ℓ x' ((T h x').1 + 1)
        (Nat.succ_le_of_lt (T h x').2) (kSeq h)).eval inst
      if inst.label u ∈ C then some (h.1 * N + x'.1, C) else none
    else none
  let outerEval : Fin N → Option (ℕ × Finset (Fin N)) := fun x' =>
    (List.finRange hBar).foldr (fun h acc => minKeyCluster (innerEval x' h) acc) none
  have hbest_eq :
      (foldListTree (hBar * clusterDepth d M ℓ)
        (fun x' : Fin N =>
          foldListTree (clusterDepth d M ℓ)
            (fun h : Fin hBar =>
              if H h x' = true then
                (clusterTree (n := n) (d := d) ρ φ M ℓ x' ((T h x').1 + 1)
                  (Nat.succ_le_of_lt (T h x').2) (kSeq h)).map fun C =>
                    if inst.label u ∈ C then some (h.1 * N + x'.1, C) else none
              else .ret none)
            (fun _ o acc => minKeyCluster o acc) none hBar (List.finRange hBar))
        (fun _ o acc => minKeyCluster o acc) none ((ℓ + 1) * M') ib.toList).eval inst =
      ib.toList.foldr (fun x' acc => minKeyCluster (outerEval x') acc) none := by
    rw [foldListTree_eval inst _ _ _ _ ((ℓ + 1) * M') ib.toList hib_len]
    congr 1; funext x' acc
    congr 1
    rw [foldListTree_eval inst _ _ _ _ hBar (List.finRange hBar) (by simp)]
    congr 1; funext h acc'
    dsimp only [innerEval]
    by_cases hH : H h x' = true
    · simp [hH]
    · simp [hH]
  rw [hbest_eq]
  have hspec_outer := foldr_minKeyCluster_spec outerEval ib.toList
  have hinner_label : ∀ (v : Fin n) (h : Fin hBar),
      innerEval (inst.label v) h =
        if u ∈ globpartCluster inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
            H T S2 h v then
          some (phasePairKey inst.label (h, v),
            (globpartCluster inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
              H T S2 h v).image inst.label)
        else none := by
    intro v h
    dsimp only [innerEval]
    rw [globpartCluster_eq]
    by_cases hvH : H h (inst.label v) = true
    · simp only [hvH, ↓reduceIte]
      rw [clusterTree_eval inst hd hρ φ M hM hM_rho ℓ v, hkSeq h]
      have hmem_iff : inst.label u ∈
          (cluster inst.graph d ρ φ inst.label v ((T h (inst.label v)).1 + 1)
            (globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h)).image
              inst.label ↔
          u ∈ cluster inst.graph d ρ φ inst.label v ((T h (inst.label v)).1 + 1)
            (globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h) := by
        simp [mem_image, inst.label.injective.eq_iff]
      by_cases huC : u ∈ cluster inst.graph d ρ φ inst.label v ((T h (inst.label v)).1 + 1)
          (globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 h)
      · simp only [hmem_iff.mpr huC, huC, ↓reduceIte]; rfl
      · simp only [show ¬ inst.label u ∈ _ from fun h => huC (hmem_iff.mp h), huC, ↓reduceIte]
    · simp [hvH]
  cases hbest : ib.toList.foldr (fun x' acc => minKeyCluster (outerEval x') acc) none with
  | none =>
      rw [hbest] at hspec_outer
      simp only [QueryTree.eval_ret]
      have hempty : globpartCaptorKeys inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
          H T S2 u = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        rcases (mem_globpartCaptorKeys_iff inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar
          mSamp H T S2 u k).mp hk with ⟨⟨h, v⟩, huC, _⟩
        have hsupp : u ∈ truncSupp inst.graph d ρ ((T h (inst.label v)).1 + 1) v := by
          rw [globpartCluster_eq] at huC
          split_ifs at huC
          · exact (cluster_spec inst.graph hd (le_of_lt hρ) hφ inst.label v _ _).2.2 huC
          · exact (Finset.notMem_empty _ huC).elim
        rw [mem_truncSupp] at hsupp
        have hv_ib : inst.label v ∈ ib := hib_sup (mem_image.mpr
          ⟨v, (mem_inverseBall inst.graph d ρ ℓ u v).mpr
            ⟨⟨(T h (inst.label v)).1 + 1, Nat.succ_lt_succ (T h (inst.label v)).2⟩, hsupp⟩, rfl⟩)
        have hnone_v : outerEval (inst.label v) = none :=
          hspec_outer (inst.label v) (Finset.mem_toList.mpr hv_ib)
        have hspec_in := foldr_minKeyCluster_spec (innerEval (inst.label v)) (List.finRange hBar)
        rw [show (List.finRange hBar).foldr _ none = none from hnone_v] at hspec_in
        have hnone_h := hspec_in h (List.mem_finRange h)
        simp only [hinner_label v h, huC, ↓reduceIte] at hnone_h
        cases hnone_h
      rw [globpartPart_eq_singleton_of_empty inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar
        mSamp H T S2 u hempty, Finset.image_singleton]
  | some pBest =>
      rcases pBest with ⟨kMin, CStar⟩
      rw [hbest] at hspec_outer
      obtain ⟨⟨xStar, hxStar_list, hxStar_eq⟩, hmin_outer⟩ := hspec_outer
      rcases mem_image.mp (hib_sub (Finset.mem_toList.mp hxStar_list)) with ⟨vStar, _, rfl⟩
      have hspec_in := foldr_minKeyCluster_spec (innerEval (inst.label vStar)) (List.finRange hBar)
      rw [show (List.finRange hBar).foldr _ none = some (kMin, CStar) from hxStar_eq] at hspec_in
      obtain ⟨⟨hStar, _, hhStar_eq⟩, _⟩ := hspec_in
      rw [hinner_label vStar hStar] at hhStar_eq
      split_ifs at hhStar_eq with huCStar
      cases hhStar_eq
      set C₀ := globpartCluster inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
        H T S2 hStar vStar
      have hk_mem : phasePairKey inst.label (hStar, vStar) ∈
          globpartCaptorKeys inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 u :=
        (mem_globpartCaptorKeys_iff inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
          H T S2 u _).mpr ⟨(hStar, vStar), huCStar, rfl⟩
      have hne : (globpartCaptorKeys inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
          H T S2 u).Nonempty := ⟨_, hk_mem⟩
      have hk_is_min : phasePairKey inst.label (hStar, vStar) =
          (globpartCaptorKeys inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp
            H T S2 u).min' hne := by
        refine le_antisymm ?_ (Finset.min'_le _ _ hk_mem)
        have hmin_in := Finset.min'_mem _ hne
        rcases (mem_globpartCaptorKeys_iff inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar
          mSamp H T S2 u _).mp hmin_in with ⟨⟨h', v'⟩, huC', hkey'⟩
        have hsupp' : u ∈ truncSupp inst.graph d ρ ((T h' (inst.label v')).1 + 1) v' := by
          rw [globpartCluster_eq] at huC'
          split_ifs at huC'
          · exact (cluster_spec inst.graph hd (le_of_lt hρ) hφ inst.label v' _ _).2.2 huC'
          · exact (Finset.notMem_empty _ huC').elim
        rw [mem_truncSupp] at hsupp'
        have hv'_ib : inst.label v' ∈ ib := hib_sup (mem_image.mpr
          ⟨v', (mem_inverseBall inst.graph d ρ ℓ u v').mpr
            ⟨⟨(T h' (inst.label v')).1 + 1, Nat.succ_lt_succ (T h' (inst.label v')).2⟩, hsupp'⟩,
            rfl⟩)
        have hspec_in' := foldr_minKeyCluster_spec (innerEval (inst.label v'))
          (List.finRange hBar)
        cases hout' : outerEval (inst.label v') with
        | none =>
            rw [show (List.finRange hBar).foldr _ none = none from hout'] at hspec_in'
            have hnone' := hspec_in' h' (List.mem_finRange h')
            simp only [hinner_label v' h', huC', ↓reduceIte] at hnone'
            cases hnone'
        | some q' =>
            rw [show (List.finRange hBar).foldr _ none = some q' from hout'] at hspec_in'
            have h1 := hmin_outer (inst.label v') (Finset.mem_toList.mpr hv'_ib) q' hout'
            have h2 := hspec_in'.2 h' (List.mem_finRange h') _
              (by simp only [hinner_label v' h', huC', ↓reduceIte]; rfl)
            dsimp only at h1 h2
            omega
      simp only [QueryTree.eval_bind, QueryTree.eval_map]
      have hC₀_le_M : #C₀ ≤ M := by
        dsimp only [C₀]
        rw [globpartCluster_eq]
        split_ifs
        · have hsub := (cluster_spec inst.graph hd (le_of_lt hρ) hφ inst.label vStar
            ((T hStar (inst.label vStar)).1 + 1)
            (globpartK inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar mSamp H T S2 hStar)).2.2
          have hle := card_truncSupp_mul_le inst.graph hd hdeg hρ
            (Nat.succ_pos (T hStar (inst.label vStar)).1) vStar
          have hdiv : (#(truncSupp inst.graph d ρ ((T hStar (inst.label vStar)).1 + 1) vStar) :
              ℝ) ≤ (M : ℝ) := ((le_div_iff₀ hρ).mpr hle).trans hM_rho
          have hMle : #(truncSupp inst.graph d ρ ((T hStar (inst.label vStar)).1 + 1) vStar) ≤
              M := by exact_mod_cast hdiv
          exact (Finset.card_le_card hsub).trans hMle
        · simp
      have hC₀_len : (C₀.image inst.label).toList.length ≤ M := by
        rw [Finset.length_toList, Finset.card_image_of_injective _ inst.label.injective]
        exact hC₀_le_M
      set A₀ := C₀ ∩ globpartFreeBeforeKey inst.graph d ρ φ inst.label c_t c_f c_v ℓ Lk hBar
        mSamp H T S2 (phasePairKey inst.label (hStar, vStar))
      have hAStar_eq :
          (foldListTree (freeBeforeKeyDepth d M M' ℓ hBar)
            (fun y => isFreeBeforeKeyTree (n := n) (d := d) ρ ρ' φ M M' ℓ hBar H T kSeq
              (phasePairKey inst.label (hStar, vStar)) y)
            (fun y b acc => if b then insert y acc else acc) ∅ M
            (C₀.image inst.label).toList).eval inst = A₀.image inst.label := by
        rw [foldListTree_eval inst _ _ _ _ M (C₀.image inst.label).toList hC₀_len]
        ext y
        rw [mem_foldr_filter_insert]
        simp only [Finset.mem_toList, mem_image, mem_inter, A₀]
        constructor
        · rintro ⟨⟨w, hwC, rfl⟩, hfree⟩
          refine ⟨w, ⟨hwC, ?_⟩, rfl⟩
          exact (isFreeBeforeKeyTree_eval inst hd hρ hρ_lt hρ' hφ M M' hM hM_rho hM' hM'_rho hℓ
            hρ'_le c_t c_f c_v Lk hBar mSamp H T S2 kSeq _ (fun h _ => hkSeq h) w).mp hfree
        · rintro ⟨w, ⟨hwC, hwF⟩, rfl⟩
          refine ⟨⟨w, hwC, rfl⟩, ?_⟩
          exact (isFreeBeforeKeyTree_eval inst hd hρ hρ_lt hρ' hφ M M' hM hM_rho hM' hM'_rho hℓ
            hρ'_le c_t c_f c_v Lk hBar mSamp H T S2 kSeq _ (fun h _ => hkSeq h) w).mpr hwF
      rw [hAStar_eq]
      obtain ⟨huA₀, hPu_iff⟩ := globpartPart_eq_filter_of_min inst.graph d ρ φ inst.label
        c_t c_f c_v ℓ Lk hBar mSamp H T S2 u hne (hStar, vStar) hk_is_min
      have hu_img : inst.label u ∈ A₀.image inst.label := mem_image.mpr ⟨u, huA₀, rfl⟩
      simp only [hu_img, ↓reduceIte]
      have hA₀_le_M : #A₀ ≤ M := (Finset.card_le_card inter_subset_left).trans hC₀_le_M
      have hA₀_len : (A₀.image inst.label).toList.length ≤ M := by
        rw [Finset.length_toList, Finset.card_image_of_injective _ inst.label.injective]
        exact hA₀_le_M
      have hnbr_A₀ : ∀ w ∈ A₀,
          (queryNeighborhoodList M (A₀.image inst.label).toList).eval inst (inst.label w) =
            (inst.graph.neighborFinset w).image inst.label := fun w hw =>
        queryNeighborhoodList_eval inst M _ hA₀_len w
          (Finset.mem_toList.mpr (mem_image.mpr ⟨w, hw, rfl⟩))
      ext y
      rw [localReachStep_iterate_mem_iff inst.graph inst.label A₀ _ hnbr_A₀ u huA₀ M hA₀_le_M y,
        mem_image]
      simp_rw [hPu_iff]
      rfl

/-! ### 3. Deterministic Small-Graph Connected-Component BFS (`smallGraphBFSTree`) -/

/-- Query depth of `smallGraphBFSTree` for vertex bound `K`. -/
abbrev smallBFSDepth (d K : ℕ) : ℕ :=
  K * (K * d)

/-- Real-cast expansion of `smallBFSDepth`. -/
theorem smallBFSDepth_cast (d K : ℕ) :
    (smallBFSDepth d K : ℝ) = (K : ℝ) * ((K : ℝ) * (d : ℝ)) := by
  change ((K * (K * d) : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_mul]

/-- Deterministic `OnlyDiscovered` BFS tree exploring up to `K` rounds of neighborhoods (at most
`K` vertices per round), returning the exact connected component of `x` whenever `n ≤ K`. -/
noncomputable def smallGraphBFSTree {n d N : ℕ} (K : ℕ) (x : Fin N) :
    (steps : ℕ) → QueryTree n d N (Finset (Fin N)) (steps * (K * d))
  | 0 => .ret {x}
  | s + 1 =>
      QueryTree.castDepth (by ring : s * (K * d) + K * d = (s + 1) * (K * d)) <|
        (smallGraphBFSTree K x s).bind fun vis =>
          (queryNeighborhoodList K vis.toList).map fun nbrMap =>
            vis ∪ vis.biUnion nbrMap

theorem smallGraphBFSTree_onlyDiscoveredWith {n d N : ℕ} (K : ℕ) (x : Fin N) :
    ∀ (s : ℕ) (known : Finset (Fin N)), x ∈ known →
      OnlyDiscoveredWith (fun disc vis => known ⊆ disc ∧ vis ⊆ disc) known
        (smallGraphBFSTree (n := n) (d := d) K x s)
  | 0, known, hx => ⟨Subset.rfl, singleton_subset_iff.mpr hx⟩
  | s + 1, known, hx => by
      refine onlyDiscoveredWith_castDepth (by ring) ?_
      refine onlyDiscoveredWith_bind (smallGraphBFSTree_onlyDiscoveredWith K x s known hx) ?_
      intro s₁ vis _ ⟨hks₁, hvis⟩
      refine onlyDiscoveredWith_map (P := fun disc nbrMap => s₁ ⊆ disc ∧ ∀ y, nbrMap y ⊆ disc)
        (fun disc nbrMap h =>
          ⟨hks₁.trans h.1, union_subset (hvis.trans h.1)
            (biUnion_subset.mpr fun y _ => h.2 y)⟩)
        (queryNeighborhoodList_onlyDiscoveredWith K vis.toList s₁
          fun y hy => hvis (Finset.mem_toList.mp hy))

theorem smallGraphBFSTree_onlyDiscovered {n d N : ℕ} (K : ℕ) (x : Fin N) (s : ℕ) :
    (smallGraphBFSTree (n := n) (d := d) K x s).OnlyDiscovered {x} :=
  onlyDiscoveredWith_to_onlyDiscovered
    (smallGraphBFSTree_onlyDiscoveredWith K x s {x} (mem_singleton_self x))

/-- On any graph instance with `n ≤ K`, `smallGraphBFSTree K (inst.label u) K` computes the exact
label image of the connected component of `u` in `inst.graph`. -/
theorem smallGraphBFSTree_mem_eval_iff {n d N : ℕ} (inst : GeneralLabelInstance n d N)
    (K : ℕ) (hnK : n ≤ K) (u : Fin n) (y : Fin N) :
    y ∈ (smallGraphBFSTree (n := n) (d := d) K (inst.label u) K).eval inst ↔
      ∃ w : Fin n, inst.graph.Reachable w u ∧ inst.label w = y := by
  classical
  have hstep : ∀ s : ℕ,
      (smallGraphBFSTree (n := n) (d := d) K (inst.label u) s).eval inst =
        (univ.filter fun w => ∃ p : inst.graph.Walk u w, p.length ≤ s).image inst.label := by
    intro s
    induction s with
    | zero =>
        simp only [smallGraphBFSTree, QueryTree.eval_ret]
        ext z; simp only [mem_singleton, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro rfl; exact ⟨u, ⟨.nil, le_rfl⟩, rfl⟩
        · rintro ⟨w, ⟨p, hlen⟩, rfl⟩
          cases p with
          | nil => rfl
          | cons _ _ => simp at hlen
    | succ s ih =>
        simp only [smallGraphBFSTree, QueryTree.eval_castDepth, QueryTree.eval_bind,
          QueryTree.eval_map, ih]
        set S := (univ.filter fun w => ∃ p : inst.graph.Walk u w, p.length ≤ s)
        have hlen : (S.image inst.label).toList.length ≤ K := by
          rw [Finset.length_toList, Finset.card_image_of_injective _ inst.label.injective]
          have : #S ≤ Fintype.card (Fin n) := Finset.card_le_univ S
          rw [Fintype.card_fin] at this; omega
        have hnbr : ∀ w ∈ S,
            (queryNeighborhoodList K (S.image inst.label).toList).eval inst (inst.label w) =
              (inst.graph.neighborFinset w).image inst.label := fun w hw =>
          queryNeighborhoodList_eval inst K _ hlen w
            (Finset.mem_toList.mpr (mem_image.mpr ⟨w, hw, rfl⟩))
        ext z
        simp only [mem_union, mem_biUnion, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro (⟨w, hw, rfl⟩ | ⟨x, ⟨v, hv, rfl⟩, hzx⟩)
          · rcases (mem_filter.mp hw).2 with ⟨p, hp⟩
            exact ⟨w, ⟨p, Nat.le_succ_of_le hp⟩, rfl⟩
          · rw [hnbr v hv, mem_image] at hzx
            rcases hzx with ⟨w, hw, rfl⟩
            rcases (mem_filter.mp hv).2 with ⟨p, hp⟩
            have hadj := (SimpleGraph.mem_neighborFinset inst.graph v w).mp hw
            refine ⟨w, ⟨p.append (.cons hadj .nil), ?_⟩, rfl⟩
            simp [SimpleGraph.Walk.length_append]; omega
        · rintro ⟨w, ⟨p, hp⟩, rfl⟩
          by_cases hle : p.length ≤ s
          · exact Or.inl ⟨w, mem_filter.mpr ⟨mem_univ w, p, hle⟩, rfl⟩
          · right
            cases hrev : p.reverse with
            | nil =>
                have hlen0 : p.reverse.length = 0 := by rw [hrev]; rfl
                rw [SimpleGraph.Walk.length_reverse] at hlen0
                omega
            | @cons _ v _ hadj p' =>
                have hlen' : p'.length ≤ s := by
                  have hlenS : p.reverse.length = p'.length + 1 := by rw [hrev]; rfl
                  rw [SimpleGraph.Walk.length_reverse] at hlenS
                  omega
                have hvS : v ∈ S := mem_filter.mpr ⟨mem_univ v, p'.reverse, by simpa using hlen'⟩
                refine ⟨inst.label v, ⟨v, hvS, rfl⟩, ?_⟩
                rw [hnbr v hvS, mem_image]
                exact ⟨w, (SimpleGraph.mem_neighborFinset inst.graph v w).mpr hadj.symm, rfl⟩
  rw [hstep K, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (mem_filter.mp hw).2 with ⟨p, _⟩
    exact ⟨w, ⟨p.reverse⟩, rfl⟩
  · rintro ⟨w, hreach, rfl⟩
    obtain ⟨q⟩ := hreach.symm
    let p := q.toPath
    have hlen_le : p.1.length ≤ K := by
      have hnd : p.1.support.Nodup := p.2.support_nodup
      have hcard_supp : p.1.support.length ≤ Fintype.card (Fin n) := by
        rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard_supp
      omega
    exact ⟨w, mem_filter.mpr ⟨mem_univ w, p.1, hlen_le⟩, rfl⟩

end

end Papers.arxiv_2605_23509
