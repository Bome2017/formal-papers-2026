module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.RadialFaces
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Radial-Graph Vertex-Connectivity Characterization (Section 4.2)

Proves `lem_cycle_to_cut` (`lem:cycle-to-cut`), `lem_make_chordless` (`lem:make-chordless`),
`thm_kappa_radial_general`, `thm_kappa_radial` (`thm:kappa-radial`, `5 ≤ Nat.card V`), and
`counterexample_kappa_radial_K4`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section KappaRadial

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- **Lemma 7 (`lem:cycle-to-cut`, `main.tex:446-495`)**: for any `G`-chordless and non-`G`-facial
cycle `C` in `Λ(G)`, `radialVerts C` is a vertex cut of `G`. -/
theorem lem_cycle_to_cut (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    {C : List (V ⊕ Face M)} (hch : IsGChordlessCycle M C) (hnfac : ¬ IsGFacialCycle M C) :
    IsVertexCut G (radialVerts C) := by
  classical
  have _ : Finite (Face M) := finite_face M
  rw [isGChordlessCycle_iff] at hch
  rcases hch with ⟨hC_rad, hchord⟩
  have hlen_ev := hC_rad.even_length_radial
  -- Rotate `C` if necessary so that `C₀[0]` is `.inl _`, preserving `radialVerts` and
  -- `IsCycleFacialEdge`.
  let r : ℕ := if (C[0]'(by omega)).isLeft then 0 else 1
  let C₀ := C.rotate r
  have hC₀_rad : IsSimpleCycleList (radialGraph M) C₀ := hC_rad.rotate r
  have hC₀_len : C₀.length = C.length := List.length_rotate C r
  have hC₀_verts : radialVerts C₀ = radialVerts C := by
    ext v; simp [C₀]
  have hC₀_0 : (C₀[0]'(by omega)).isLeft = true := by
    have hrot : C₀[0]'(by omega) = C[r % C.length]'(Nat.mod_lt _ (by omega)) := by
      simp [C₀, List.getElem_rotate]
    rw [hrot]
    by_cases h0 : (C[0]'(by omega)).isLeft = true
    · have hr : r = 0 := by simp [r, h0]
      simpa [hr] using h0
    · have hr : r = 1 := by simp [r, h0]
      have h0f : (C[0]'(by omega)).isLeft = false := Bool.eq_false_iff.mpr h0
      simp only [hr, Nat.mod_eq_of_lt (by omega : 1 < C.length)]
      have hadj := (isSimpleCycleList_iff.mp hC_rad).2.2 0 (by omega)
      simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < C.length)] at hadj
      cases h0' : C[0]'(by omega) <;> cases h1' : C[1]'(by omega) <;> simp_all
  rcases hlen_ev with ⟨⟨m, hm⟩, hge4⟩
  have hlen_m : C₀.length = 2 * m := by omega
  -- Extract `v : Fin m → V` and `f : Fin m → Face M` along `C₀`.
  have hC₀_rad' := isSimpleCycleList_iff.mp hC₀_rad
  have hpar : ∀ k : ℕ, (hk : k < C₀.length) → (C₀[k]'hk).isLeft = decide (k % 2 = 0) := by
    intro k
    induction k with
    | zero => intro _; simpa using hC₀_0
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj := hC₀_rad'.2.2 k (by omega)
      simp only [Nat.mod_eq_of_lt hk] at hadj
      have hne : (C₀[k]'(by omega)).isLeft ≠ (C₀[k + 1]'hk).isLeft := by
        cases h1 : C₀[k]'(by omega) <;> cases h2' : C₀[k + 1]'hk <;> simp_all
      rw [hprev] at hne
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hk1' : (k + 1) % 2 = 1 := by omega
        rw [hk0] at hne; rw [hk1']
        cases hcur : (C₀[k + 1]'hk).isLeft <;> simp_all
      · have hk1' : (k + 1) % 2 = 0 := by omega
        rw [hk1] at hne; rw [hk1']
        cases hcur : (C₀[k + 1]'hk).isLeft <;> simp_all
  let v : Fin m → V := fun i ↦
    match h : C₀[2 * i.1]'(by omega) with
    | .inl x => x
    | .inr _ => False.elim (by have := hpar (2 * i.1) (by omega); rw [h] at this; simp at this)
  let f : Fin m → Face M := fun i ↦
    match h : C₀[2 * i.1 + 1]'(by omega) with
    | .inr g => g
    | .inl _ => False.elim (by
        have hp := hpar (2 * i.1 + 1) (by omega); rw [h] at hp
        have h1 : (2 * i.1 + 1) % 2 = 1 := by omega
        simp [h1] at hp)
  have hv_eq : ∀ i : Fin m, C₀[2 * i.1]'(by omega) = .inl (v i) := by
    intro i; dsimp only [v]; split
    · rename_i x hx; exact hx
    · rename_i g hg; have := hpar (2 * i.1) (by omega); rw [hg] at this; simp at this
  have hf_eq : ∀ i : Fin m, C₀[2 * i.1 + 1]'(by omega) = .inr (f i) := by
    intro i; dsimp only [f]; split
    · rename_i g hg; exact hg
    · rename_i x hx; have hp := hpar (2 * i.1 + 1) (by omega); rw [hx] at hp
      have h1 : (2 * i.1 + 1) % 2 = 1 := by omega
      simp [h1] at hp
  have hv_inj : Function.Injective v := fun i j h ↦
    Fin.ext (by
      have := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp
        ((hv_eq i).trans ((congrArg Sum.inl h).trans (hv_eq j).symm))
      omega)
  have hf_inj : Function.Injective f := fun i j h ↦
    Fin.ext (by
      have := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp
        ((hf_eq i).trans ((congrArg Sum.inr h).trans (hf_eq j).symm))
      omega)
  have hm0 : 0 < m := by omega
  let nextM : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm0⟩
  have hstep_adj : ∀ i : Fin m,
      VertexIncidentFace M (v i) (f i) ∧ VertexIncidentFace M (v (nextM i)) (f i) := by
    intro i
    constructor
    · have hadj := hC₀_rad'.2.2 (2 * i.1) (by omega)
      simp only [Nat.mod_eq_of_lt (by omega : 2 * i.1 + 1 < C₀.length), hv_eq i, hf_eq i] at hadj
      exact hadj
    · have hadj := hC₀_rad'.2.2 (2 * i.1 + 1) (by omega)
      have hmod : (2 * i.1 + 1 + 1) % C₀.length = 2 * (nextM i).1 := by
        dsimp only [nextM]
        by_cases hi : i.1 + 1 < m
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]; omega
        · have hi_eq : i.1 = m - 1 := by omega
          rw [show i.1 + 1 = m by omega, Nat.mod_self,
            show 2 * i.1 + 1 + 1 = C₀.length by omega, Nat.mod_self]
      simp only [hmod, hf_eq i, hv_eq (nextM i)] at hadj
      exact hadj
  -- Since `C` is non-`G`-facial, we must have `3 ≤ m` (if `m = 2`, `radialVerts C = {v 0, v 1} ⊆
  -- ∂(f 0)`!).
  have hm3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m = 2 := by omega
    apply hnfac
    rw [isGFacialCycle_iff]
    refine ⟨hC_rad, f ⟨0, hm0⟩, fun w hw ↦ ?_⟩
    rw [← hC₀_verts, mem_radialVerts] at hw
    obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hw
    have hp := hpar k hk
    rw [hwk] at hp
    have hevk : k % 2 = 0 := of_decide_eq_true hp.symm
    have hi_lt : k / 2 < m := by omega
    have hidx : 2 * (k / 2) = k := by omega
    have hweq : w = v ⟨k / 2, hi_lt⟩ := Sum.inl.inj (hwk.symm.trans (by
      simpa [hidx] using hv_eq ⟨k / 2, hi_lt⟩))
    rw [hweq]
    have hcases : k / 2 = 0 ∨ k / 2 = 1 := by omega
    rcases hcases with h0 | h1
    · simpa [h0] using (hstep_adj ⟨0, hm0⟩).1
    · have hnxt : nextM ⟨0, hm0⟩ = ⟨k / 2, hi_lt⟩ := Fin.ext (by simp [nextM, h1, hm2])
      rw [← hnxt]; exact (hstep_adj ⟨0, hm0⟩).2
  -- Build the shortcut cycle `C'` in `augRadialGraph M`: omit `f i` whenever `s(v i, v (nextM i))`
  -- lies on `∂(f i)`.
  let seg : Fin m → List (V ⊕ Face M) := fun i ↦
    if EdgeIncidentFace M s(v i, v (nextM i)) (f i) then [.inl (v i)] else [.inl (v i), .inr (f i)]
  let C' : List (V ⊕ Face M) := (List.finRange m).flatMap seg
  have hmem_C' : ∀ x : V ⊕ Face M, x ∈ C' ↔
      (∃ i : Fin m, x = .inl (v i)) ∨
      (∃ i : Fin m, ¬ EdgeIncidentFace M s(v i, v (nextM i)) (f i) ∧ x = .inr (f i)) := by
    intro x
    simp only [C', List.mem_flatMap, List.mem_finRange, true_and, seg]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hed
      · simp only [List.mem_singleton] at hi; exact Or.inl ⟨i, hi⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, hed, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, hnot, rfl⟩)
      · refine ⟨i, ?_⟩; split_ifs <;> simp
      · refine ⟨i, ?_⟩; simp [hnot]
  have hverts_C' : ∀ w : V, (.inl w : V ⊕ Face M) ∈ C' ↔ w ∈ radialVerts C := by
    intro w
    rw [hmem_C', ← hC₀_verts, mem_radialVerts]
    simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨i, rfl⟩; rw [← hv_eq i]; exact List.getElem_mem _
    · intro hw
      obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hw
      have hp := hpar k hk
      rw [hwk] at hp
      have hevk : k % 2 = 0 := of_decide_eq_true hp.symm
      refine ⟨⟨k / 2, by omega⟩, ?_⟩
      have h1 := hv_eq ⟨k / 2, by omega⟩
      simp only [show 2 * (k / 2) = k by omega, hwk] at h1
      exact Sum.inl.inj h1
  -- Prove `IsSimpleCycleList (augRadialGraph M) C'`.
  have hC'_nodup : C'.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ ↦ ?_, ?_⟩
    · dsimp only [seg]; split_ifs <;> simp
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange m)
      intro i j _ _ hij
      change List.Disjoint (seg i) (seg j)
      rw [List.disjoint_left]
      intro x hxi hxj
      dsimp only [seg] at hxi hxj
      split_ifs at hxi <;> split_ifs at hxj <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi hxj
      all_goals
        rcases hxi with rfl | rfl <;> try rcases hxj with h | h
        all_goals first
          | exact hij (hv_inj (Sum.inl.inj h))
          | exact hij (hf_inj (Sum.inr.inj h))
          | exact Sum.inl_ne_inr h
          | exact Sum.inr_ne_inl h
          | exact hij (hv_inj (Sum.inl.inj hxj))
  have hC'_len3 : 3 ≤ C'.length := by
    have h1 : ∀ i : Fin m, 1 ≤ (seg i).length := fun i ↦ by
      dsimp only [seg]; split_ifs <;> simp
    have hsum : (List.finRange m).length ≤ C'.length := by
      dsimp only [C']; rw [List.length_flatMap]
      have hgen : ∀ l : List (Fin m), l.length ≤ (l.map fun i ↦ (seg i).length).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a l ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have ha := h1 a
          omega
      exact hgen (List.finRange m)
    rw [List.length_finRange] at hsum; omega
  -- Helper: cumulative prefix lengths and element lookup for `C' = (List.finRange m).flatMap seg`.
  let prefLen : ℕ → ℕ := fun t ↦ (((List.finRange m).take t).flatMap seg).length
  have hpref_0 : prefLen 0 = 0 := rfl
  have hpref_m : prefLen m = C'.length := by
    dsimp only [prefLen, C']
    rw [List.take_of_length_le (by simp)]
  have hpref_succ : ∀ t : ℕ, (ht : t < m) →
      prefLen (t + 1) = prefLen t + (seg ⟨t, ht⟩).length := by
    intro t ht
    dsimp only [prefLen]
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.flatMap_append,
      List.length_append]
    simp [List.getElem_finRange]
  have hmono : ∀ a b : ℕ, a ≤ b → prefLen a ≤ prefLen b := by
    intro a b hab
    dsimp only [prefLen]
    rcases List.take_prefix_take_left hab (l := List.finRange m) with ⟨rest, hrest⟩
    rw [← hrest, List.flatMap_append, List.length_append]; omega
  have hget_seg : ∀ (t : ℕ) (ht : t < m) (r : ℕ) (hr : r < (seg ⟨t, ht⟩).length),
      C'[prefLen t + r]'(by
        have h1 := hmono (t + 1) m (by omega)
        rw [hpref_succ t ht, hpref_m] at h1; omega) = (seg ⟨t, ht⟩)[r]'hr := by
    intro t ht r hr
    have hsplit : List.finRange m =
        (List.finRange m).take t ++ [⟨t, ht⟩] ++ (List.finRange m).drop (t + 1) := by
      have h1 := (List.take_append_drop t (List.finRange m)).symm
      have h2' : (List.finRange m).drop t = ⟨t, ht⟩ :: (List.finRange m).drop (t + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]
        simp [List.getElem_finRange]
      rw [h2'] at h1
      simpa [List.append_assoc] using h1
    have hC'_eq : C' = ((List.finRange m).take t).flatMap seg ++
        seg ⟨t, ht⟩ ++ ((List.finRange m).drop (t + 1)).flatMap seg := by
      dsimp only [C']; conv_lhs => rw [hsplit]
      simp [List.flatMap_append, List.append_assoc]
    have hlen_pre : (((List.finRange m).take t).flatMap seg).length = prefLen t := rfl
    have hget : ((((List.finRange m).take t).flatMap seg ++ seg ⟨t, ht⟩) ++
        ((List.finRange m).drop (t + 1)).flatMap seg)[prefLen t + r]'(by
          rw [← hC'_eq]
          have h1 := hmono (t + 1) m (by omega)
          rw [hpref_succ t ht, hpref_m] at h1; omega) = (seg ⟨t, ht⟩)[r]'hr := by
      rw [List.getElem_append_left (by rw [List.length_append, hlen_pre]; omega),
        List.getElem_append_right (by rw [hlen_pre]; omega)]
      congr 1; omega
    simpa only [← hC'_eq] using hget
  -- Adjacent elements of `C'` are adjacent in `augRadialGraph M`.
  have hC'_step : ∀ (k : ℕ) (hk : k < C'.length),
      (augRadialGraph M).Adj (C'[k]'hk) (C'[(k + 1) % C'.length]'(Nat.mod_lt _ (by omega))) := by
    intro k hk
    -- Find unique `t < m` with `prefLen t ≤ k < prefLen (t + 1)`.
    have hex_t : ∃ t : ℕ, t < m ∧ prefLen t ≤ k ∧ k < prefLen (t + 1) := by
      have hfind : ∀ n : ℕ, n ≤ m → k < prefLen n →
          ∃ t : ℕ, t < n ∧ prefLen t ≤ k ∧ k < prefLen (t + 1) := by
        intro n; induction n with
        | zero => intro _ hk0; rw [hpref_0] at hk0; omega
        | succ n ih =>
          intro hnm hkn
          by_cases hkn' : k < prefLen n
          · obtain ⟨t, ht, h1, h2'⟩ := ih (by omega) hkn'
            exact ⟨t, by omega, h1, h2'⟩
          · exact ⟨n, by omega, by omega, hkn⟩
      exact hfind m le_rfl (by rwa [hpref_m])
    obtain ⟨t, ht, hle, hlt⟩ := hex_t
    rw [hpref_succ t ht] at hlt
    let i : Fin m := ⟨t, ht⟩
    have hk_eq : k = prefLen t + (k - prefLen t) := by omega
    have hr_lt : k - prefLen t < (seg i).length := by dsimp only [i]; omega
    have hcur : C'[k]'hk = (seg i)[k - prefLen t]'hr_lt := by
      have := hget_seg t ht (k - prefLen t) hr_lt
      simpa only [← hk_eq] using this
    -- Determine `C'[(k + 1) % C'.length]`:
    have hnext_seg : C'[prefLen ((t + 1) % m)]'(by
        have hpos : 0 < (seg ⟨(t + 1) % m, Nat.mod_lt _ hm0⟩).length := by
          dsimp only [seg]; split_ifs <;> simp
        have h1 := hmono (((t + 1) % m) + 1) m (Nat.mod_lt _ hm0)
        rw [hpref_succ ((t + 1) % m) (Nat.mod_lt _ hm0), hpref_m] at h1; omega) =
        .inl (v (nextM i)) := by
      have hpos : 0 < (seg ⟨(t + 1) % m, Nat.mod_lt _ hm0⟩).length := by
        dsimp only [seg]; split_ifs <;> simp
      have h0 := hget_seg ((t + 1) % m) (Nat.mod_lt _ hm0) 0 hpos
      have hseg0 : (seg ⟨(t + 1) % m, Nat.mod_lt _ hm0⟩)[0]'hpos = .inl (v (nextM i)) := by
        dsimp only [seg, nextM]; split_ifs <;> rfl
      simpa only [Nat.add_zero, hseg0] using h0
    by_cases hed : EdgeIncidentFace M s(v i, v (nextM i)) (f i)
    · have hlen1 : (seg i).length = 1 := by simp [seg, hed]
      have hdiff0 : k - prefLen t = 0 := by omega
      have hcur_val : C'[k]'hk = .inl (v i) := by
        rw [hcur]; simp only [hdiff0]; simp [seg, hed]
      have hmod_eq : (k + 1) % C'.length = prefLen ((t + 1) % m) := by
        have hk1 : k + 1 = prefLen (t + 1) := by rw [hpref_succ t ht, hlen1]; omega
        by_cases ht1 : t + 1 < m
        · rw [Nat.mod_eq_of_lt ht1, hk1, Nat.mod_eq_of_lt]
          have hpos : 0 < (seg ⟨t + 1, ht1⟩).length := by dsimp only [seg]; split_ifs <;> simp
          have h1 := hmono (t + 2) m (by omega)
          rw [hpref_succ (t + 1) ht1, hpref_m] at h1; omega
        · have htm : t + 1 = m := by omega
          rw [hk1, htm, Nat.mod_self, hpref_m, Nat.mod_self, hpref_0]
      rw [hcur_val]
      simp only [hmod_eq, hnext_seg, augRadialGraph_adj_inl_inl]
      obtain ⟨d, _, hedge⟩ := (edgeIncidentFace_iff M).mp hed
      rcases Sym2.eq_iff.mp hedge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact h1 ▸ h2' ▸ d.adj
      · exact h1 ▸ h2' ▸ d.adj.symm
    · have hlen2 : (seg i).length = 2 := by simp [seg, hed]
      have hcases : k - prefLen t = 0 ∨ k - prefLen t = 1 := by omega
      rcases hcases with hd0 | hd1
      · have hcur_val : C'[k]'hk = .inl (v i) := by
          rw [hcur]; simp only [hd0]; simp [seg, hed]
        have hlt_len : k + 1 < C'.length := by
          have h1 := hmono (t + 1) m (by omega)
          have hlen2' : (seg ⟨t, ht⟩).length = 2 := hlen2
          rw [hpref_succ t ht, hlen2', hpref_m] at h1; omega
        have hnxt_val : C'[(k + 1) % C'.length]'(Nat.mod_lt _ (by omega)) = .inr (f i) := by
          simp only [Nat.mod_eq_of_lt hlt_len]
          have h1 := hget_seg t ht 1 (by change 1 < (seg i).length; omega)
          have hseg1 : (seg ⟨t, ht⟩)[1]'(by change 1 < (seg i).length; omega) = .inr (f i) := by
            change (seg i)[1]'(by omega) = .inr (f i); simp [seg, hed]
          simpa only [show prefLen t + 1 = k + 1 by omega, hseg1] using h1
        rw [hcur_val, hnxt_val]
        exact (hstep_adj i).1
      · have hcur_val : C'[k]'hk = .inr (f i) := by
          rw [hcur]; simp only [hd1]; simp [seg, hed]
        have hmod_eq : (k + 1) % C'.length = prefLen ((t + 1) % m) := by
          have hk1 : k + 1 = prefLen (t + 1) := by rw [hpref_succ t ht, hlen2]; omega
          by_cases ht1 : t + 1 < m
          · rw [Nat.mod_eq_of_lt ht1, hk1, Nat.mod_eq_of_lt]
            have hpos : 0 < (seg ⟨t + 1, ht1⟩).length := by dsimp only [seg]; split_ifs <;> simp
            have h1 := hmono (t + 2) m (by omega)
            rw [hpref_succ (t + 1) ht1, hpref_m] at h1; omega
          · have htm : t + 1 = m := by omega
            rw [hk1, htm, Nat.mod_self, hpref_m, Nat.mod_self, hpref_0]
        rw [hcur_val]
        simp only [hmod_eq, hnext_seg]
        exact (hstep_adj i).2
  have hC'_cyc : IsSimpleCycleList (augRadialGraph M) C' :=
    (isSimpleCycleList_iff).mpr ⟨hC'_len3, hC'_nodup, hC'_step⟩
  -- Every `C`-facial edge `s(v i, v (nextM i))` on `∂(f i)` is a cycle edge of `C'`.
  have hfac_edge_in_C' : ∀ i : Fin m, EdgeIncidentFace M s(v i, v (nextM i)) (f i) →
      s(.inl (v i), .inl (v (nextM i))) ∈ cycleEdges C' := by
    intro i hed
    have hget0 : ∀ (t : ℕ) (ht : t < m),
        ∃ hk : prefLen t < C'.length, C'[prefLen t]'hk = .inl (v ⟨t, ht⟩) := by
      intro t ht
      have hpos : 0 < (seg ⟨t, ht⟩).length := by dsimp only [seg]; split_ifs <;> simp
      have hlt : prefLen t < C'.length := by
        have h1 := hmono (t + 1) m (by omega); rw [hpref_succ t ht, hpref_m] at h1; omega
      have h0 := hget_seg t ht 0 hpos
      have hseg0 : (seg ⟨t, ht⟩)[0]'hpos = .inl (v ⟨t, ht⟩) := by
        dsimp only [seg]; split_ifs <;> rfl
      exact ⟨hlt, by simpa only [Nat.add_zero, hseg0] using h0⟩
    obtain ⟨hk_i, hCi⟩ := hget0 i.1 i.2
    obtain ⟨hk_n, hCn⟩ := hget0 (nextM i).1 (nextM i).2
    have hlen1 : (seg i).length = 1 := by simp [seg, hed]
    have hmod_eq : (prefLen i.1 + 1) % C'.length = prefLen (nextM i).1 := by
      have h1 : prefLen i.1 + 1 = prefLen (i.1 + 1) := by rw [hpref_succ i.1 i.2, hlen1]
      dsimp only [nextM]
      by_cases ht1 : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt ht1, h1, Nat.mod_eq_of_lt (by
          have hpos : 0 < (seg ⟨i.1 + 1, ht1⟩).length := by dsimp only [seg]; split_ifs <;> simp
          have h2' := hmono (i.1 + 2) m (by omega)
          rw [hpref_succ (i.1 + 1) ht1, hpref_m] at h2'; omega)]
      · have htm : i.1 + 1 = m := by omega
        rw [h1, htm, Nat.mod_self, hpref_m, Nat.mod_self]; rfl
    refine ⟨prefLen i.1, hk_i, ?_⟩
    simp only [hCi, hmod_eq, hCn]
  -- Apply `exists_jordanPartition` to `C'` on `augRadialMap h2 M`!
  obtain ⟨J⟩ := exists_jordanPartition (augRadialGraph_connected h2 M) (augRadialMap h2 M) hC'_cyc
  by_cases hboth :
      (∃ a : V, ∃ ha : (.inl a : V ⊕ Face M) ∉ C', J.vertSide (.inl a) ha = false) ∧
      (∃ b : V, ∃ hb : (.inl b : V ⊕ Face M) ∉ C', J.vertSide (.inl b) hb = true)
  · rcases hboth with ⟨⟨a, ha, haF⟩, ⟨b, hb, hbT⟩⟩
    rw [isVertexCut_iff]
    intro hpre
    have ha' : a ∉ radialVerts C := fun h ↦ ha ((hverts_C' a).mpr h)
    have hb' : b ∉ radialVerts C := fun h ↦ hb ((hverts_C' b).mpr h)
    obtain ⟨p⟩ := hpre ⟨a, ha'⟩ ⟨b, hb'⟩
    have hr : ((augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ C'}ᶜ)).Reachable
        ⟨.inl a, ha⟩ ⟨.inl b, hb⟩ :=
      ⟨p.map (⟨fun z ↦ ⟨.inl z.1, fun h ↦ z.2 ((hverts_C' z.1).mp h)⟩, fun hab ↦ hab⟩ :
        G.induce (radialVerts C)ᶜ →g (augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ C'}ᶜ))⟩
    exact J.not_reachable_of_ne_side ha hb (by rw [haF, hbT]; decide) hr
  · -- One side `s` of `C'` contains NO `G`-vertex! Show `C` is `G`-facial via
    -- `J.same_side_const_of_noncycle_eq` — contradiction!
    exfalso
    have hex_empty : ∃ s : Bool, ∀ a : V, (ha : (.inl a : V ⊕ Face M) ∉ C') →
        J.vertSide (.inl a) ha ≠ s := by
      by_cases hF : ∃ a : V, ∃ ha : (.inl a : V ⊕ Face M) ∉ C', J.vertSide (.inl a) ha = false
      · refine ⟨true, fun a ha hT ↦ hboth ⟨hF, ⟨a, ha, hT⟩⟩⟩
      · push Not at hF; exact ⟨false, hF⟩
    obtain ⟨s, hs_empty⟩ := hex_empty
    let eTri : G.Dart ≃ Face (augRadialMap h2 M) := Equiv.ofBijective _ (triFace_bijective h2 M)
    let ψ : Face (augRadialMap h2 M) → Face M := fun F ↦ faceOf M (eTri.symm F)
    have hψ_tri : ∀ d : G.Dart, ψ (triFace h2 M d) = faceOf M d := fun d ↦ by
      change faceOf M (eTri.symm (eTri d)) = faceOf M d
      rw [Equiv.symm_apply_apply]
    have hψ_const : ∀ F₁ F₂ : Face (augRadialMap h2 M),
        J.faceSide F₁ = s → J.faceSide F₂ = s → ψ F₁ = ψ F₂ := by
      refine J.same_side_const_of_noncycle_eq (augRadialGraph_connected h2 M) hC'_cyc s ψ ?_
      intro x hnc hxs
      obtain ⟨y, rfl⟩ := (augRadialDartEquiv h2 M).surjective x
      rcases y with d | (d | d)
      · -- `gDart M d` cannot be non-cycle on side `s`!
        exfalso
        rw [augRadialDartEquiv_inl, faceOf_gDart] at hxs
        have hd_fst_in : d.fst ∈ radialVerts C := by
          rw [← hverts_C']
          by_contra hnot
          have h1 := J.incident_face_eq_vertSide hnot
            ((vertexIncidentFace_triFace_iff h2 M d (.inl d.fst)).mpr (Or.inl rfl))
          exact hs_empty d.fst hnot (h1.symm.trans hxs)
        have hd_snd_in : d.snd ∈ radialVerts C := by
          rw [← hverts_C']
          by_contra hnot
          have h1 := J.incident_face_eq_vertSide hnot
            ((vertexIncidentFace_triFace_iff h2 M d (.inl d.snd)).mpr (Or.inr (Or.inl rfl)))
          exact hs_empty d.snd hnot (h1.symm.trans hxs)
        have hfac_e := isCycleFacialEdge_iff.mp (hchord d.fst d.snd hd_fst_in hd_snd_in d.adj)
        -- Transfer `IsCycleFacialEdge M C` to `C₀ = C.rotate r`, giving `s(v i, v (nextM i))` on
        -- `∂(f i)`.
        rcases hfac_e with ⟨j, hj, fj, hed_fj, hdir⟩
        have hlen_pos : 0 < C.length := by omega
        -- Define `j1 := (j + C.length - r) % C.length` (since `r ≤ 1 < C.length`):
        have hr_lt : r < C.length := by dsimp only [r]; split_ifs <;> omega
        let j1 : ℕ := (j + C.length - r) % C.length
        have hj1_lt : j1 < C₀.length := by rw [hC₀_len]; exact Nat.mod_lt _ hlen_pos
        have hget_rot : ∀ t : ℕ, C₀[(j1 + t) % C₀.length]'(Nat.mod_lt _ (by omega)) =
            C[(j + t) % C.length]'(Nat.mod_lt _ hlen_pos) := by
          intro t
          simp only [C₀, List.getElem_rotate, hC₀_len]
          congr 1
          dsimp only [j1]
          calc (((j + C.length - r) % C.length + t) % C.length + r) % C.length
              = ((j + C.length - r) % C.length + t + r) % C.length := by
                rw [Nat.add_mod _ r, Nat.mod_mod, ← Nat.add_mod]
            _ = ((j + C.length - r) % C.length + (r + t)) % C.length := by congr 1; omega
            _ = (j + C.length - r + (r + t)) % C.length := by
                rw [Nat.add_mod _ (r + t), Nat.mod_mod, ← Nat.add_mod]
            _ = ((j + t) + C.length) % C.length := by congr 1; omega
            _ = (j + t) % C.length := Nat.add_mod_right _ _
        have hC₀_j1_0 : C₀[j1]'hj1_lt = C[j]'hj := by
          have := hget_rot 0
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hj1_lt, Nat.mod_eq_of_lt hj] at this
          exact this
        have hC₀_j1_1 : C₀[(j1 + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) =
            C[(j + 1) % C.length]'(Nat.mod_lt _ hlen_pos) := hget_rot 1
        have hC₀_j1_2 : C₀[(j1 + 2) % C₀.length]'(Nat.mod_lt _ (by omega)) =
            C[(j + 2) % C.length]'(Nat.mod_lt _ hlen_pos) := hget_rot 2
        have hj1_even : j1 % 2 = 0 := by
          have hp := hpar j1 hj1_lt
          rw [hC₀_j1_0] at hp
          rcases hdir with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> rw [h0] at hp <;>
            exact of_decide_eq_true hp.symm
        let idx : Fin m := ⟨j1 / 2, by omega⟩
        have hj1_eq : 2 * idx.1 = j1 := by dsimp only [idx]; omega
        have h_fidx : f idx = fj := by
          have h1 := hf_eq idx
          have hidx1 : 2 * idx.1 + 1 = (j1 + 1) % C₀.length := by
            rw [hj1_eq, Nat.mod_eq_of_lt (show j1 + 1 < C₀.length by omega)]
          simp only [hidx1, hC₀_j1_1] at h1
          rcases hdir with ⟨_, hf', _⟩ | ⟨_, hf', _⟩ <;> exact Sum.inr.inj (h1.symm.trans hf')
        have h_vidx_pair : (v idx = d.fst ∧ v (nextM idx) = d.snd) ∨
            (v idx = d.snd ∧ v (nextM idx) = d.fst) := by
          have h0 := hv_eq idx
          simp only [hj1_eq, hC₀_j1_0] at h0
          have h2' := hv_eq (nextM idx)
          have hmod2 : 2 * (nextM idx).1 = (j1 + 2) % C₀.length := by
            dsimp only [nextM, idx]
            by_cases hlt : j1 / 2 + 1 < m
            · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
            · rw [show j1 / 2 + 1 = m by omega, Nat.mod_self,
                show j1 + 2 = C₀.length by omega, Nat.mod_self]
          simp only [hmod2, hC₀_j1_2] at h2'
          rcases hdir with ⟨ha, _, hb⟩ | ⟨ha, _, hb⟩
          · left; exact ⟨Sum.inl.inj (h0.symm.trans ha), Sum.inl.inj (h2'.symm.trans hb)⟩
          · right; exact ⟨Sum.inl.inj (h0.symm.trans ha), Sum.inl.inj (h2'.symm.trans hb)⟩
        have hed_idx : EdgeIncidentFace M s(v idx, v (nextM idx)) (f idx) := by
          rw [h_fidx]
          rcases h_vidx_pair with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
          · rw [h1, h2']; exact hed_fj
          · rw [h1, h2', Sym2.eq_swap]; exact hed_fj
        have hmem := hfac_edge_in_C' idx hed_idx
        rcases hmem with ⟨ki, hki, hedge⟩
        apply hnc ki hki
        rw [augRadialDartEquiv_inl]
        change s(Sum.inl d.fst, Sum.inl d.snd) = _
        rw [← hedge]
        rcases h_vidx_pair with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
        · rw [h1, h2']
        · rw [h1, h2', Sym2.eq_swap]
      · -- `outDart M d`: `faceOf (outDart d) = triFace (M.facePerm⁻¹ d)`,
        -- `faceOf (inDart d) = triFace d`.
        rw [augRadialDartEquiv_inr_inl, outDart_symm, faceOf_outDart, faceOf_inDart, hψ_tri, hψ_tri]
        have hf1 := faceOf_facePerm M (M.facePerm⁻¹ d)
        rw [show M.facePerm (M.facePerm⁻¹ d) = d from Equiv.apply_symm_apply M.facePerm d] at hf1
        exact hf1.symm
      · -- `inDart M d`
        rw [augRadialDartEquiv_inr_inr, inDart_symm, faceOf_inDart, faceOf_outDart, hψ_tri, hψ_tri]
        have hf1 := faceOf_facePerm M (M.facePerm⁻¹ d)
        rw [show M.facePerm (M.facePerm⁻¹ d) = d from Equiv.apply_symm_apply M.facePerm d] at hf1
        exact hf1
    -- Pick a face `F₀` on side `s` (from cycle dart 0 of `C'`) and let `g₀ := ψ F₀`.
    have hs0 := J.cycle_dart_sides 0 (by omega) (hC'_step 0 (by omega))
    let d0_C' : (augRadialGraph M).Dart :=
      ⟨(C'[0]'(by omega), C'[1 % C'.length]'(Nat.mod_lt _ (by omega))), hC'_step 0 (by omega)⟩
    let F₀ : Face (augRadialMap h2 M) :=
      if s then faceOf (augRadialMap h2 M) d0_C' else faceOf (augRadialMap h2 M) d0_C'.symm
    have hF₀_side : J.faceSide F₀ = s := by
      cases s
      · simpa [F₀, d0_C'] using hs0.2
      · simpa [F₀, d0_C'] using hs0.1
    let g₀ : Face M := ψ F₀
    -- Every `w ∈ radialVerts C` lies on `C'`, hence on a face of side `s`, hence on `∂g₀`!
    apply hnfac
    rw [isGFacialCycle_iff]
    refine ⟨hC_rad, g₀, fun w hw ↦ ?_⟩
    have hwC' : (.inl w : V ⊕ Face M) ∈ C' := (hverts_C' w).mpr hw
    obtain ⟨ki, hki, hCki⟩ := List.getElem_of_mem hwC'
    have hski := J.cycle_dart_sides ki hki (hC'_step ki hki)
    let dki : (augRadialGraph M).Dart :=
      ⟨(C'[ki]'hki, C'[(ki + 1) % C'.length]'(Nat.mod_lt _ (by omega))), hC'_step ki hki⟩
    let Fw : Face (augRadialMap h2 M) :=
      if s then faceOf (augRadialMap h2 M) dki else faceOf (augRadialMap h2 M) dki.symm
    have hFw_side : J.faceSide Fw = s := by
      cases s
      · simpa [Fw, dki] using hski.2
      · simpa [Fw, dki] using hski.1
    have hψ_eq : ψ Fw = g₀ := hψ_const Fw F₀ hFw_side hF₀_side
    obtain ⟨dw, hdw⟩ := (triFace_bijective h2 M).2 Fw
    have hdg₀ : faceOf M dw = g₀ := by rw [← hψ_tri dw, hdw, hψ_eq]
    have hw_inc_Fw : VertexIncidentFace (augRadialMap h2 M) (.inl w) (triFace h2 M dw) := by
      rw [hdw]
      cases s
      · simpa [Fw, dki, hCki] using vertexIncidentFace_snd (augRadialMap h2 M) dki.symm
      · simpa [Fw, dki, hCki] using vertexIncidentFace_fst (augRadialMap h2 M) dki
    have htri := (vertexIncidentFace_triFace_iff h2 M dw (.inl w)).mp hw_inc_Fw
    rcases htri with h1 | h2' | h3
    · rw [Sum.inl.inj h1, ← hdg₀]; exact vertexIncidentFace_fst M dw
    · rw [Sum.inl.inj h2', ← hdg₀]; exact vertexIncidentFace_snd M dw
    · exact absurd h3 Sum.inl_ne_inr

/-- **Lemma 8 (`lem:make-chordless`, `main.tex:497-527`)**: for every minimum vertex cut `S` of a
`3`-vertex-connected planar map `M`, there exists a `G`-chordless and non-`G`-facial cycle `C` in
`Λ(G)` with `radialVerts C = S`. -/
theorem lem_make_chordless (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {S : Set V} (hS : IsMinVertexCut G S) :
    ∃ C : List (V ⊕ Face M),
      IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C ∧ radialVerts C = S := by
  classical
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  have _ : Finite (Face M) := finite_face M
  obtain ⟨C, hsep, hVC⟩ := lem_separating_of_isMinVertexCut h2 M hS
  have hnfac : ¬ IsGFacialCycle M C := fun hfac ↦ lem_nonsep h3 M hfac hsep
  have hsep' := (isGSeparatingCycle_iff h2 M).mp hsep
  refine ⟨C, ?_, hnfac, hVC⟩
  rw [isGChordlessCycle_iff]
  refine ⟨hsep'.1, fun u w hu hw hadj ↦ ?_⟩
  by_contra hnfac_e
  -- `C` has a non-`C`-facial chord `{u, w}` with `u, w ∈ V_G(C)`.
  -- Rotate `C` so `C₀[0] = .inl u`, and locate `C₀[q] = .inl w` (`0 < q < C₀.length`).
  have hC_rad := hsep'.1
  have hC_rad' := isSimpleCycleList_iff.mp hC_rad
  obtain ⟨p, hp, hCp⟩ := List.getElem_of_mem hu
  let C₀ := C.rotate p
  have hC₀_rad : IsSimpleCycleList (radialGraph M) C₀ := hC_rad.rotate p
  have hC₀_rad' := isSimpleCycleList_iff.mp hC₀_rad
  have hC₀_len : C₀.length = C.length := List.length_rotate C p
  have hC₀_0 : C₀[0]'(by omega) = .inl u := by
    simp only [C₀, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hp, hCp]
  have hw₀ : (.inl w : V ⊕ Face M) ∈ C₀ := (List.mem_rotate).mpr hw
  obtain ⟨q, hq, hCq⟩ := List.getElem_of_mem hw₀
  have hq_pos : 0 < q := by
    by_contra h0; have : q = 0 := by omega
    subst this; exact hadj.ne (Sum.inl.inj (hC₀_0.symm.trans hCq))
  -- Check that `q ≠ 2` and `q ≠ C₀.length - 2` (otherwise `u, w` are consecutive on `C` through
  -- some face `f`, so by `edgeIncidentFace_of_adj_of_threeConnected`, `{u, w}` IS `C`-facial!).
  have h_not_consec : q ≠ 2 ∧ q ≠ C₀.length - 2 := by
    constructor
    · intro hq2
      have h1_lt : 1 < C₀.length := by omega
      have h01 := hC₀_rad'.2.2 0 (by omega)
      have h12 := hC₀_rad'.2.2 1 h1_lt
      simp only [zero_add, Nat.mod_eq_of_lt h1_lt, hC₀_0] at h01
      simp only [show (1 + 1) % C₀.length = q by rw [Nat.mod_eq_of_lt (by omega), hq2], hCq] at h12
      cases hf : C₀[1]'h1_lt with
      | inl x => exact radialGraph_adj_inl_inl M u x (by rwa [hf] at h01)
      | inr fj =>
        have huf : VertexIncidentFace M u fj := by rwa [hf] at h01
        have hwf : VertexIncidentFace M w fj := by rwa [hf] at h12
        have hed := edgeIncidentFace_of_adj_of_threeConnected h3 M hadj huf hwf
        apply hnfac_e
        rw [isCycleFacialEdge_iff]
        refine ⟨p, hp, fj, hed, Or.inl ⟨hCp, ?_, ?_⟩⟩
        · have hrot1 : C₀[1]'h1_lt = C[(1 + p) % C.length]'(Nat.mod_lt _ (by omega)) := by
            simp [C₀, List.getElem_rotate]
          simp only [show (p + 1) % C.length = (1 + p) % C.length by congr 1; omega, ← hrot1, hf]
        · have hrot2 : C₀[q]'hq = C[(2 + p) % C.length]'(Nat.mod_lt _ (by omega)) := by
            simp [C₀, List.getElem_rotate, hq2]
          simp only [show (p + 2) % C.length = (2 + p) % C.length by congr 1; omega, ← hrot2, hCq]
    · intro hqm2
      have hq1_lt : q + 1 < C₀.length := by omega
      have hq0 := hC₀_rad'.2.2 q hq
      have hq1 := hC₀_rad'.2.2 (q + 1) hq1_lt
      simp only [Nat.mod_eq_of_lt hq1_lt, hCq] at hq0
      have hmod0 : (q + 1 + 1) % C₀.length = 0 := by
        rw [show q + 1 + 1 = C₀.length by omega, Nat.mod_self]
      simp only [hmod0, hC₀_0] at hq1
      cases hf : C₀[q + 1]'hq1_lt with
      | inl x => exact radialGraph_adj_inl_inl M w x (by rwa [hf] at hq0)
      | inr fj =>
        have hwf : VertexIncidentFace M w fj := by rwa [hf] at hq0
        have huf : VertexIncidentFace M u fj := by rwa [hf] at hq1
        have hed := edgeIncidentFace_of_adj_of_threeConnected h3 M hadj huf hwf
        apply hnfac_e
        rw [isCycleFacialEdge_iff]
        let p' := (q + p) % C.length
        have hp' : p' < C.length := Nat.mod_lt _ (by omega)
        refine ⟨p', hp', fj, hed, Or.inr ⟨?_, ?_, ?_⟩⟩
        · have hrot := List.getElem_rotate C p q hq
          simpa [C₀, p', hCq] using hrot.symm
        · have hrot := List.getElem_rotate C p (q + 1) hq1_lt
          have hidx : (p' + 1) % C.length = (q + 1 + p) % C.length := by
            dsimp only [p']
            rw [Nat.add_mod ((q + p) % C.length) 1, Nat.mod_mod, ← Nat.add_mod]
            congr 1; omega
          simp only [hidx]; simpa [C₀, hf] using hrot.symm
        · have hidx : (p' + 2) % C.length = p := by
            dsimp only [p']
            rw [Nat.add_mod ((q + p) % C.length) 2, Nat.mod_mod, ← Nat.add_mod]
            rw [show q + p + 2 = p + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
          simp only [hidx]; exact hCp
  -- Since `C₀` is bipartite and `C₀[0] = .inl u`, `C₀[q] = .inl w`, `q` is even, so `4 ≤ q ≤ |C₀| -
  -- 4`!
  have hpar : ∀ k : ℕ, (hk : k < C₀.length) → (C₀[k]'hk).isLeft = decide (k % 2 = 0) := by
    intro k; induction k with
    | zero => intro _; simp [hC₀_0]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hadj' := hC₀_rad'.2.2 k (by omega)
      simp only [Nat.mod_eq_of_lt hk] at hadj'
      have hne : (C₀[k]'(by omega)).isLeft ≠ (C₀[k + 1]'hk).isLeft := by
        cases h1 : C₀[k]'(by omega) <;> cases h2' : C₀[k + 1]'hk <;> simp_all
      rw [hprev] at hne
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · have hk1' : (k + 1) % 2 = 1 := by omega
        rw [hk0] at hne; rw [hk1']
        cases hcur : (C₀[k + 1]'hk).isLeft <;> simp_all
      · have hk1' : (k + 1) % 2 = 0 := by omega
        rw [hk1] at hne; rw [hk1']
        cases hcur : (C₀[k + 1]'hk).isLeft <;> simp_all
  have hq_even : q % 2 = 0 := by
    have := hpar q hq; rw [hCq] at this; exact of_decide_eq_true this.symm
  have hlen_even : Even C₀.length := by
    rw [hC₀_len]; exact hC_rad.even_length_radial.1
  rcases hlen_even with ⟨m, hm⟩
  have hq_bounds : 4 ≤ q ∧ q + 4 ≤ C₀.length := by omega
  -- Split `C₀` into two simple cycles `C₁ := C₀.take (q + 1)` and `C₂ := C₀.drop q ++ [.inl u]`
  -- in `augRadialGraph M`, sharing ONLY the `G`-edge `s(.inl u, .inl w)`!
  let C₁ : List (V ⊕ Face M) := C₀.take (q + 1)
  let C₂ : List (V ⊕ Face M) := C₀.drop q ++ [.inl u]
  have hC₁_len : C₁.length = q + 1 := by simp [C₁]; omega
  have hC₂_len : C₂.length = C₀.length - q + 1 := by simp [C₂]
  have hC₁_cyc : IsSimpleCycleList (augRadialGraph M) C₁ := by
    rw [isSimpleCycleList_iff]
    refine ⟨by omega, hC₀_rad'.2.1.take, fun i hi ↦ ?_⟩
    rw [hC₁_len] at hi
    by_cases hiq : i < q
    · have hmod : (i + 1) % C₁.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, C₁, List.getElem_take]
      have hstep := hC₀_rad'.2.2 i (by omega)
      simp only [Nat.mod_eq_of_lt (by omega : i + 1 < C₀.length)] at hstep
      exact (radialGraph_le_augRadialGraph M) hstep
    · have hi_eq : i = q := by omega
      have hmod : (i + 1) % C₁.length = 0 := by rw [hi_eq, hC₁_len, Nat.mod_self]
      simp only [hmod]
      simp only [hi_eq, C₁, List.getElem_take, hCq, hC₀_0]
      exact hadj.symm
  have hC₂_cyc : IsSimpleCycleList (augRadialGraph M) C₂ := by
    rw [isSimpleCycleList_iff]
    refine ⟨by omega, ?_, fun i hi ↦ ?_⟩
    · refine List.nodup_append.mpr ⟨hC₀_rad'.2.1.drop, List.nodup_singleton _, fun x hx y hy ↦ ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      intro hxu; subst hxu
      obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hx
      rw [List.getElem_drop] at hxj
      have hidx := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp (hxj.trans hC₀_0.symm)
      omega
    · rw [hC₂_len] at hi
      by_cases hi1 : i + 1 < C₀.length - q
      · have hmod : (i + 1) % C₂.length = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, C₂]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_drop, List.getElem_drop]
        have hstep := hC₀_rad'.2.2 (q + i) (by omega)
        have hq1 : (q + i + 1) % C₀.length = q + (i + 1) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hq1] at hstep
        exact (radialGraph_le_augRadialGraph M) hstep
      · by_cases hi2 : i + 1 = C₀.length - q
        · have hmod : (i + 1) % C₂.length = i + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, C₂]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_drop]
          simp only [List.length_drop, show i + 1 - (C₀.length - q) = 0 by omega,
            List.getElem_cons_zero]
          have hstep := hC₀_rad'.2.2 (q + i) (by omega)
          have hmod0 : (q + i + 1) % C₀.length = 0 := by
            rw [show q + i + 1 = C₀.length by omega, Nat.mod_self]
          simp only [hmod0, hC₀_0] at hstep
          exact (radialGraph_le_augRadialGraph M) hstep
        · have hi_eq : i = C₀.length - q := by omega
          have hmod0 : (i + 1) % C₂.length = 0 := by
            rw [show i + 1 = C₂.length by omega, Nat.mod_self]
          simp only [hmod0, C₂]
          rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_drop]
          simp only [List.length_drop, show i - (C₀.length - q) = 0 by omega,
            List.getElem_cons_zero, Nat.add_zero, hCq]
          exact hadj
  -- Both `C₁` and `C₂` have strictly fewer `G`-vertices than `C`!
  have hV_C₁_ssub : radialVerts C₁ ⊂ S := by
    rw [← hVC]
    refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · exact (List.mem_rotate).mp (List.mem_of_mem_take hx)
    · -- `C₀[q + 2]` is a `G`-vertex of `C` not in `C₁`!
      have hq2_lt : q + 2 < C₀.length := by omega
      cases hz : C₀[q + 2]'hq2_lt with
      | inr _ =>
        have hp := hpar (q + 2) hq2_lt; rw [hz] at hp
        have h0 : (q + 2) % 2 = 0 := by omega
        simp [h0] at hp
      | inl z =>
        have hz_in : z ∈ radialVerts C :=
          (List.mem_rotate).mp (by rw [← hz]; exact List.getElem_mem _)
        have hz_C1 : (.inl z : V ⊕ Face M) ∈ C₁ := hsub hz_in
        obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem hz_C1
        rw [hC₁_len] at hj
        simp only [C₁, List.getElem_take] at hzj
        have hidx := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp (hzj.trans hz.symm)
        omega
  have hV_C₂_ssub : radialVerts C₂ ⊂ S := by
    rw [← hVC]
    refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · rw [mem_radialVerts] at hx
      simp only [C₂, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact (List.mem_rotate).mp (List.mem_of_mem_drop hx)
      · rw [Sum.inl.inj hx]; exact hu
    · -- `C₀[2]` is a `G`-vertex of `C` not in `C₂`!
      have h2_lt : 2 < C₀.length := by omega
      cases hz : C₀[2]'h2_lt with
      | inr _ =>
        have hp := hpar 2 h2_lt; rw [hz] at hp; simp at hp
      | inl z =>
        have hz_in : z ∈ radialVerts C :=
          (List.mem_rotate).mp (by rw [← hz]; exact List.getElem_mem _)
        have hz_C2 : (.inl z : V ⊕ Face M) ∈ C₂ := hsub hz_in
        simp only [C₂, List.mem_append, List.mem_singleton] at hz_C2
        rcases hz_C2 with hmem | hEq
        · obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem hmem
          rw [List.getElem_drop] at hzj
          have hidx := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp (hzj.trans hz.symm)
          omega
        · have hidx := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp
            ((hC₀_0.trans hEq.symm).trans hz.symm)
          omega
  -- Compare `χ_C` with `χ_C1 + χ_C2` via `faceColor_sub_const_of_same_jump`!
  rcases hsep' with ⟨_, J, ⟨a₀, ha₀, ha₀F⟩, ⟨b₀, hb₀, hb₀T⟩⟩
  obtain ⟨J₁⟩ := exists_jordanPartition (augRadialGraph_connected h2 M) (augRadialMap h2 M) hC₁_cyc
  obtain ⟨J₂⟩ := exists_jordanPartition (augRadialGraph_connected h2 M) (augRadialMap h2 M) hC₂_cyc
  let χC : Face (augRadialMap h2 M) → ZMod 2 := fun F ↦ if J.faceSide F then 1 else 0
  let χ1 : Face (augRadialMap h2 M) → ZMod 2 := fun F ↦ if J₁.faceSide F then 1 else 0
  let χ2 : Face (augRadialMap h2 M) → ZMod 2 := fun F ↦ if J₂.faceSide F then 1 else 0
  have hjump_of_J : ∀ {L : List (V ⊕ Face M)} (hL : IsSimpleCycleList (augRadialGraph M) L)
      (JL : JordanPartition (augRadialMap h2 M) L) (e : (augRadialGraph M).Dart),
      (if JL.faceSide (faceOf (augRadialMap h2 M) e) then (1 : ZMod 2) else 0) -
        (if JL.faceSide (faceOf (augRadialMap h2 M) e.symm) then (1 : ZMod 2) else 0) =
        if e.edge ∈ cycleEdges L then 1 else 0 := by
    intro L hL JL e
    by_cases he : e.edge ∈ cycleEdges L
    · simp only [he, ↓reduceIte]
      rcases he with ⟨i, hi, hedge⟩
      have hsides := JL.cycle_dart_sides i hi ((isSimpleCycleList_iff.mp hL).2.2 i hi)
      dsimp only at hsides
      rcases Sym2.eq_iff.mp hedge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · have heq : e = ⟨(L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))),
            (isSimpleCycleList_iff.mp hL).2.2 i hi⟩ := by apply Dart.ext; exact Prod.ext h1 h2'
        rw [heq, hsides.1, hsides.2]; decide
      · have heq : e.symm = ⟨(L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))),
            (isSimpleCycleList_iff.mp hL).2.2 i hi⟩ := by apply Dart.ext; exact Prod.ext h2' h1
        have heq' : e = (⟨(L[i]'hi, L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))),
            (isSimpleCycleList_iff.mp hL).2.2 i hi⟩ : (augRadialGraph M).Dart).symm := by
          rw [← heq, Dart.symm_symm]
        rw [heq', Dart.symm_symm, hsides.1, hsides.2]; decide
    · simp only [he, ↓reduceIte]
      rw [JL.noncycle_edge_same_side e (fun i hi h ↦ he ⟨i, hi, h⟩), sub_self]
  have hC_aug : IsSimpleCycleList (augRadialGraph M) C := by
    rw [isSimpleCycleList_iff]
    exact ⟨hC_rad'.1, hC_rad'.2.1, fun i hi ↦ (radialGraph_le_augRadialGraph M) (hC_rad'.2.2 i hi)⟩
  -- Edge set relation: `cycleEdges C = cycleEdges C₀ = (cycleEdges C₁ Δ cycleEdges C₂)`.
  have hE_rot : cycleEdges C = cycleEdges C₀ := by
    ext e
    simp only [mem_cycleEdges, hC₀_len]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(i + C.length - p) % C.length, Nat.mod_lt _ (by omega), ?_⟩
      simp only [C₀, List.getElem_rotate]
      have h1 : ((i + C.length - p) % C.length + p) % C.length = i := by
        rw [Nat.add_mod ((i + C.length - p) % C.length) p, Nat.mod_mod, ← Nat.add_mod,
          show i + C.length - p + p = i + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have h2' : (((i + C.length - p) % C.length + 1) % C.length + p) % C.length =
          (i + 1) % C.length := by
        calc (((i + C.length - p) % C.length + 1) % C.length + p) % C.length
            = ((i + C.length - p) % C.length + 1 + p) % C.length := by
              rw [Nat.add_mod _ p, Nat.mod_mod, ← Nat.add_mod]
          _ = ((i + C.length - p) % C.length + (p + 1)) % C.length := by congr 1; omega
          _ = (i + C.length - p + (p + 1)) % C.length := by
              rw [Nat.add_mod _ (p + 1), Nat.mod_mod, ← Nat.add_mod]
          _ = ((i + 1) + C.length) % C.length := by congr 1; omega
          _ = (i + 1) % C.length := Nat.add_mod_right _ _
      simp only [h1, h2']
    · rintro ⟨i, hi, rfl⟩
      refine ⟨(i + p) % C.length, Nat.mod_lt _ (by omega), ?_⟩
      simp only [C₀, List.getElem_rotate]
      have h2' : (((i + 1) % C.length) + p) % C.length = ((i + p) % C.length + 1) % C.length := by
        rw [Nat.add_mod ((i + 1) % C.length) p, Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((i + p) % C.length) 1, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      simp only [h2']
  have hE_split : ∀ e : Sym2 (V ⊕ Face M),
      (if e ∈ cycleEdges C then (1 : ZMod 2) else 0) =
        (if e ∈ cycleEdges C₁ then 1 else 0) + (if e ∈ cycleEdges C₂ then 1 else 0) := by
    intro e
    rw [hE_rot]
    have he1_iff : e ∈ cycleEdges C₁ ↔
        (∃ (i : ℕ) (hi : i < q), e = s(C₀[i]'(by omega), C₀[i + 1]'(by omega))) ∨
        e = s(.inl u, .inl w) := by
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hC₁_len] at hi
        by_cases hiq : i < q
        · left; refine ⟨i, hiq, ?_⟩
          simp only [Nat.mod_eq_of_lt (by omega : i + 1 < C₁.length), C₁, List.getElem_take]
        · right
          have hi_eq : i = q := by omega
          have hmod0 : (i + 1) % C₁.length = 0 := by rw [hi_eq, hC₁_len, Nat.mod_self]
          simp only [hmod0]
          simp only [hi_eq, C₁, List.getElem_take, hCq, hC₀_0, Sym2.eq_swap]
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · refine ⟨i, by omega, ?_⟩
          simp only [Nat.mod_eq_of_lt (by omega : i + 1 < C₁.length), C₁, List.getElem_take]
        · refine ⟨q, by omega, ?_⟩
          simp only [show (q + 1) % C₁.length = 0 by rw [hC₁_len, Nat.mod_self],
            C₁, List.getElem_take, hCq, hC₀_0, Sym2.eq_swap]
    have he2_iff : e ∈ cycleEdges C₂ ↔
        (∃ (i : ℕ) (hi : q ≤ i ∧ i < C₀.length),
          e = s(C₀[i]'hi.2, C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ (by omega)))) ∨
        e = s(.inl u, .inl w) := by
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hC₂_len] at hi
        by_cases hi1 : i + 1 < C₀.length - q
        · left; refine ⟨q + i, ⟨by omega, by omega⟩, ?_⟩
          simp only [Nat.mod_eq_of_lt (by omega : i + 1 < C₂.length), C₂]
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_drop, List.getElem_drop]
          simp only [Nat.mod_eq_of_lt (by omega : q + i + 1 < C₀.length),
            show q + (i + 1) = q + i + 1 by omega]
        · by_cases hi2 : i + 1 = C₀.length - q
          · left; refine ⟨q + i, ⟨by omega, by omega⟩, ?_⟩
            simp only [Nat.mod_eq_of_lt (by omega : i + 1 < C₂.length), C₂]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_drop]
            simp only [List.length_drop, show i + 1 - (C₀.length - q) = 0 by omega,
              List.getElem_cons_zero, show (q + i + 1) % C₀.length = 0 by
                rw [show q + i + 1 = C₀.length by omega, Nat.mod_self], hC₀_0]
          · right
            have hi_eq : i = C₀.length - q := by omega
            simp only [show (i + 1) % C₂.length = 0 by rw [show i + 1 =
              C₂.length by omega, Nat.mod_self], C₂]
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_drop]
            simp only [List.length_drop, show i - (C₀.length - q) = 0 by omega,
              List.getElem_cons_zero, Nat.add_zero, hCq]
      · rintro (⟨i, ⟨hiq, hilt⟩, rfl⟩ | rfl)
        · refine ⟨i - q, by omega, ?_⟩
          by_cases hi1 : i + 1 < C₀.length
          · simp only [Nat.mod_eq_of_lt (by omega : i - q + 1 < C₂.length),
              Nat.mod_eq_of_lt hi1, C₂]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega),
              List.getElem_drop, List.getElem_drop]
            simp only [show q + (i - q) = i by omega, show q + (i - q + 1) = i + 1 by omega]
          · have hi_eq : i = C₀.length - 1 := by omega
            simp only [Nat.mod_eq_of_lt (by omega : i - q + 1 < C₂.length),
              show (i + 1) % C₀.length = 0 by rw [show i + 1 = C₀.length by omega, Nat.mod_self],
              hC₀_0, C₂]
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega),
              List.getElem_drop]
            simp only [List.length_drop, show i - q + 1 - (C₀.length - q) = 0 by omega,
              List.getElem_cons_zero, show q + (i - q) = i by omega]
        · refine ⟨C₀.length - q, by omega, ?_⟩
          simp only [show (C₀.length - q + 1) % C₂.length = 0 by rw [← hC₂_len, Nat.mod_self], C₂]
          rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp; omega),
            List.getElem_drop]
          simp only [List.length_drop, Nat.sub_self, List.getElem_cons_zero, Nat.add_zero, hCq]
    -- Show `e ∈ cycleEdges C₀` is disjoint from `{s(.inl u, .inl w)}` and splits disjointly
    -- between `i < q` and `q ≤ i < C₀.length`!
    have hnot_uw : s(.inl u, .inl w) ∉ cycleEdges C₀ := by
      rintro ⟨i, hi, hedge⟩
      have hadj' := hC₀_rad'.2.2 i hi
      rcases Sym2.eq_iff.mp hedge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · rw [← h1, ← h2'] at hadj'; exact radialGraph_adj_inl_inl M u w hadj'
      · rw [← h1, ← h2'] at hadj'; exact radialGraph_adj_inl_inl M w u hadj'
    have hdisj_parts : ∀ (i : ℕ) (hi : i < q) (j : ℕ) (hj : q ≤ j ∧ j < C₀.length),
        s(C₀[i]'(by omega), C₀[i + 1]'(by omega)) ≠
          s(C₀[j]'hj.2, C₀[(j + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) := by
      intro i hi j hj hedge
      rcases Sym2.eq_iff.mp hedge with ⟨h1, _⟩ | ⟨h1, h2'⟩
      · have := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp h1; omega
      · have hidx1 := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp h1
        have hidx2 := (List.Nodup.getElem_inj_iff hC₀_rad'.2.1).mp h2'
        by_cases hj1 : j + 1 < C₀.length
        · rw [Nat.mod_eq_of_lt hj1] at hidx1; omega
        · rw [show (j + 1) % C₀.length = 0 by rw [show j + 1 =
          C₀.length by omega, Nat.mod_self]] at hidx1
          omega
    by_cases huw : e = s(.inl u, .inl w)
    · subst huw
      have h1 : s(.inl u, .inl w) ∈ cycleEdges C₁ := he1_iff.mpr (Or.inr rfl)
      have h2' : s(.inl u, .inl w) ∈ cycleEdges C₂ := he2_iff.mpr (Or.inr rfl)
      simp only [hnot_uw, h1, h2', ↓reduceIte]; decide
    · by_cases h1 : e ∈ cycleEdges C₁
      · rcases he1_iff.mp h1 with ⟨i, hi, rfl⟩ | h
        · have h0 : s(C₀[i]'(by omega), C₀[i + 1]'(by omega)) ∈ cycleEdges C₀ :=
            ⟨i, by omega, by simp [Nat.mod_eq_of_lt (by omega : i + 1 < C₀.length)]⟩
          have h2' : s(C₀[i]'(by omega), C₀[i + 1]'(by omega)) ∉ cycleEdges C₂ := by
            intro hc2
            rcases he2_iff.mp hc2 with ⟨j, hj, heq⟩ | heq
            · exact hdisj_parts i hi j hj heq
            · exact huw heq
          simp [h0, h1, h2']
        · exact (huw h).elim
      · by_cases h2' : e ∈ cycleEdges C₂
        · rcases he2_iff.mp h2' with ⟨j, hj, rfl⟩ | h
          · have h0 : s(C₀[j]'hj.2, C₀[(j + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) ∈
                cycleEdges C₀ := ⟨j, hj.2, rfl⟩
            simp [h0, h1, h2']
          · exact (huw h).elim
        · have h0 : e ∉ cycleEdges C₀ := by
            rintro ⟨i, hi, rfl⟩
            by_cases hiq : i < q
            · exact h1 (he1_iff.mpr (Or.inl ⟨i, hiq, by
                simp [Nat.mod_eq_of_lt (by omega : i + 1 < C₀.length)]⟩))
            · exact h2' (he2_iff.mpr (Or.inl ⟨i, ⟨by omega, hi⟩, rfl⟩))
          simp [h0, h1, h2']
  have hsame : ∀ e : (augRadialGraph M).Dart,
      χC (faceOf (augRadialMap h2 M) e) - χC (faceOf (augRadialMap h2 M) e.symm) =
        (χ1 (faceOf (augRadialMap h2 M) e) + χ2 (faceOf (augRadialMap h2 M) e)) -
        (χ1 (faceOf (augRadialMap h2 M) e.symm) + χ2 (faceOf (augRadialMap h2 M) e.symm)) := by
    intro e
    have hc := hjump_of_J hC_aug J e
    have h1 := hjump_of_J hC₁_cyc J₁ e
    have h2' := hjump_of_J hC₂_cyc J₂ e
    dsimp only [χC, χ1, χ2]
    rw [hc, hE_split e.edge, ← h1, ← h2']
    ring
  have hconst := faceColor_sub_const_of_same_jump (augRadialGraph_connected h2 M)
    (augRadialMap h2 M) χC (fun F ↦ χ1 F + χ2 F) hsame
  obtain ⟨u_a, _, hadj_a⟩ := h2.exists_adj_compl_of_two a₀ a₀
  obtain ⟨u_b, _, hadj_b⟩ := h2.exists_adj_compl_of_two b₀ b₀
  let da : G.Dart := ⟨(a₀, u_a), hadj_a⟩
  let db : G.Dart := ⟨(b₀, u_b), hadj_b⟩
  have hχC_a : χC (triFace h2 M da) = 0 := by
    have h := J.incident_face_eq_vertSide ha₀
      ((vertexIncidentFace_triFace_iff h2 M da (.inl a₀)).mpr (Or.inl rfl))
    simp [χC, h, ha₀F]
  have hχC_b : χC (triFace h2 M db) = 1 := by
    have h := J.incident_face_eq_vertSide hb₀
      ((vertexIncidentFace_triFace_iff h2 M db (.inl b₀)).mpr (Or.inl rfl))
    simp [χC, h, hb₀T]
  have hsum_ne : χ1 (triFace h2 M da) + χ2 (triFace h2 M da) ≠
      χ1 (triFace h2 M db) + χ2 (triFace h2 M db) := by
    intro heq
    have hc := hconst (triFace h2 M da) (triFace h2 M db)
    rw [hχC_a, hχC_b, heq] at hc
    have h01 : (0 : ZMod 2) = 1 := by
      calc (0 : ZMod 2) = 0 - (χ1 (triFace h2 M db) + χ2 (triFace h2 M db)) +
            (χ1 (triFace h2 M db) + χ2 (triFace h2 M db)) := by ring
        _ = 1 - (χ1 (triFace h2 M db) + χ2 (triFace h2 M db)) +
            (χ1 (triFace h2 M db) + χ2 (triFace h2 M db)) := by rw [hc]
        _ = 1 := by ring
    exact absurd h01 (by decide)
  -- Either `J₁` separates `a₀, b₀` or `J₂` separates `a₀, b₀` -> strictly smaller vertex cut!
  have hcut_of_diff : ∀ {L : List (V ⊕ Face M)}
      (JL : JordanPartition (augRadialMap h2 M) L),
      radialVerts L ⊂ S →
      (if JL.faceSide (triFace h2 M da) then (1 : ZMod 2) else 0) ≠
        (if JL.faceSide (triFace h2 M db) then (1 : ZMod 2) else 0) → False := by
    intro L JL hssub hne
    have haL : (.inl a₀ : V ⊕ Face M) ∉ L := fun h ↦ ha₀ (by rw [← hVC] at hssub; exact hssub.1 h)
    have hbL : (.inl b₀ : V ⊕ Face M) ∉ L := fun h ↦ hb₀ (by rw [← hVC] at hssub; exact hssub.1 h)
    have hsa := JL.incident_face_eq_vertSide haL
      ((vertexIncidentFace_triFace_iff h2 M da (.inl a₀)).mpr (Or.inl rfl))
    have hsb := JL.incident_face_eq_vertSide hbL
      ((vertexIncidentFace_triFace_iff h2 M db (.inl b₀)).mpr (Or.inl rfl))
    have hne_side : JL.vertSide (.inl a₀) haL ≠ JL.vertSide (.inl b₀) hbL := fun heq ↦
      hne (by rw [hsa, hsb, heq])
    have hcutL : IsVertexCut G (radialVerts L) := by
      rw [isVertexCut_iff]
      intro hpre
      obtain ⟨r⟩ := hpre ⟨a₀, haL⟩ ⟨b₀, hbL⟩
      exact JL.not_reachable_of_ne_side haL hbL hne_side
        ⟨r.map (⟨fun z ↦ ⟨.inl z.1, z.2⟩, fun hab ↦ hab⟩ :
          G.induce (radialVerts L)ᶜ →g (augRadialGraph M).induce ({x : V ⊕ Face M | x ∈ L}ᶜ))⟩
    have hle := (isMinVertexCut_iff.mp hS).2 (radialVerts L) hcutL
    rw [← (Set.toFinite S).cast_ncard_eq, ← (Set.toFinite (radialVerts L)).cast_ncard_eq] at hle
    have hle' : S.ncard ≤ (radialVerts L).ncard := by exact_mod_cast hle
    have hlt := Set.ncard_lt_ncard hssub (Set.toFinite S)
    omega
  by_cases h1 : χ1 (triFace h2 M da) ≠ χ1 (triFace h2 M db)
  · exact hcut_of_diff J₁ hV_C₁_ssub h1
  · push Not at h1
    apply hcut_of_diff J₂ hV_C₂_ssub
    intro h2'
    dsimp only [χ2] at hsum_ne
    exact hsum_ne (by rw [h1, h2'])

/-- **General radial-cycle characterization of vertex connectivity** (`thm:kappa-radial`, valid for
all finite `3`-vertex-connected planar maps including `K_4`):
`G.vertexConnectivity = min (ENat.card V - 1) (⨅ C, (C.length / 2 : ℕ∞))` over all `G`-chordless,
non-`G`-facial cycles `C` in `Λ(G)`. -/
theorem thm_kappa_radial_general (h3 : G.IsVertexConnected 3) (M : PlanarMap G) :
    G.vertexConnectivity =
      min (ENat.card V - 1)
        (⨅ (C : List (V ⊕ Face M)) (_ : IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C),
          ((C.length / 2 : ℕ) : ENat)) := by
  classical
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  have hne : Nonempty V := h3.nonempty
  refine le_antisymm ?_ ?_
  · refine le_min SimpleGraph.vertexConnectivity_le_card_sub_one ?_
    refine le_iInf₂ fun C ⟨hch, hnfac⟩ ↦ ?_
    have hcut : IsVertexCut G (radialVerts C) := lem_cycle_to_cut h2 M hch hnfac
    have hlen : C.length / 2 = (radialVerts C).ncard := by
      have h := radial_cycle_length_eq_two_mul_ncard M (isGChordlessCycle_iff.mp hch).1
      omega
    rw [hlen, (Set.toFinite (radialVerts C)).cast_ncard_eq]
    by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (radialVerts C).encard = m :=
      ⟨(radialVerts C).ncard, (Set.toFinite _).cast_ncard_eq.symm⟩
    rw [hm] at hlt
    have hm1_le : ((m + 1 : ℕ) : ENat) ≤ G.vertexConnectivity := by
      cases hκ : G.vertexConnectivity with
      | top => simp
      | coe k =>
        rw [hκ] at hlt
        have hmk : m < k := by exact_mod_cast hlt
        exact_mod_cast (show m + 1 ≤ k by omega)
    have hvc : G.IsVertexConnected (m + 1) :=
      (isVertexConnected_iff_le_vertexConnectivity (G := G) (m + 1)).mpr hm1_le
    exact isVertexCut_iff.mp hcut
      ((isVertexConnected_iff.mp hvc).2 (by rw [hm]; exact_mod_cast Nat.lt_succ_self m))
  · by_cases htop : ∃ S : Set V, IsVertexCut G S
    · -- `G` has a vertex cut, hence a minimum vertex cut `S`.
      let _ : Fintype (Set V) := Fintype.ofFinite (Set V)
      let Cuts : Finset (Set V) := Finset.univ.filter fun T ↦ IsVertexCut G T
      have hneC : Cuts.Nonempty := by
        rcases htop with ⟨S, hS⟩; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
      obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image Cuts (fun T ↦ T.ncard) hneC
      have hmin : IsMinVertexCut G S :=
        isMinVertexCut_iff.mpr ⟨(Finset.mem_filter.mp hSmem).2, fun T hT ↦ by
          rw [← (Set.toFinite S).cast_ncard_eq, ← (Set.toFinite T).cast_ncard_eq]
          exact_mod_cast hSmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩
      obtain ⟨C, hch, hnfac, hVC⟩ := lem_make_chordless h3 M hmin
      have hκ : S.encard = G.vertexConnectivity := hmin.encard_eq_vertexConnectivity
      have hlen : C.length / 2 = S.ncard := by
        rw [← hVC]
        have := radial_cycle_length_eq_two_mul_ncard M (isGChordlessCycle_iff.mp hch).1
        omega
      calc min (ENat.card V - 1)
            (⨅ (C : List (V ⊕ Face M)) (_ : IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C),
              ((C.length / 2 : ℕ) : ENat))
          ≤ ((C.length / 2 : ℕ) : ENat) :=
            le_trans (min_le_right _ _) (iInf₂_le C ⟨hch, hnfac⟩)
        _ = S.encard := by rw [hlen, (Set.toFinite S).cast_ncard_eq]
        _ = G.vertexConnectivity := hκ
    · -- `G` has no vertex cut at all (i.e. `G` is complete), so `G.vertexConnectivity = |V| - 1`.
      push Not at htop
      have hcomplete : G.vertexConnectivity = ENat.card V - 1 := by
        refine le_antisymm SimpleGraph.vertexConnectivity_le_card_sub_one ?_
        have hvc : G.IsVertexConnected (Nat.card V - 1) := by
          rw [isVertexConnected_iff]
          refine ⟨?_, fun S _ ↦ by by_contra hc; exact htop S (isVertexCut_iff.mpr hc)⟩
          rw [ENat.card_eq_coe_natCard]
          have h4 : 4 ≤ Nat.card V := h3.add_one_le_natCard
          exact_mod_cast (show Nat.card V - 1 + 1 ≤ Nat.card V by omega)
        have hle := (isVertexConnected_iff_le_vertexConnectivity (G := G) (Nat.card V - 1)).mp hvc
        rw [ENat.card_eq_coe_natCard]
        simpa only [ENat.natCast_sub, Nat.cast_one] using hle
      rw [hcomplete]
      exact min_le_left _ _

/-- **Lemma 6 (`thm:kappa-radial`, `main.tex:429-436`)**, sharp repaired form for `5 ≤ Nat.card V`:
for every finite `3`-vertex-connected planar map `M` on at least `5` vertices, `G` is non-complete
(since `K_5` is non-planar) and `G.vertexConnectivity` equals half the minimum length of a
`G`-chordless, non-`G`-facial cycle in `Λ(G)`. -/
theorem thm_kappa_radial (h3 : G.IsVertexConnected 3) (M : PlanarMap G) (hcard : 5 ≤ Nat.card V) :
    (∃ C : List (V ⊕ Face M), IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C) ∧
    G.vertexConnectivity =
      ⨅ (C : List (V ⊕ Face M)) (_ : IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C),
        ((C.length / 2 : ℕ) : ENat) := by
  classical
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  -- Since `5 ≤ Nat.card V` and `G` is planar (`¬ IsMinor K_5 G`), `G` cannot be complete, so `G`
  -- has a vertex cut!
  have hnot_top : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hall
    push Not at hall
    have hpl : G.IsWagnerPlanar := by
      have hne : Nonempty V := h3.nonempty
      obtain ⟨u, _, hadj⟩ := h2.exists_adj_compl_of_two hne.some hne.some
      exact planarMap_isWagnerPlanar M (h2.connected (by decide)) ⟨⟨(hne.some, u), hadj⟩⟩
    have hK5 : IsMinor (completeGraph (Fin 5)) G := by
      let _ : Fintype V := Fintype.ofFinite V
      have hcard' : 5 ≤ Fintype.card V := by rwa [← Nat.card_eq_fintype_card]
      let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
      let emb : Fin 5 → V := fun i ↦ e ⟨i.1, by omega⟩
      have hemb_inj : Function.Injective emb := fun i j h ↦ by
        have := e.injective h; exact Fin.ext (by simpa using congrArg Fin.val this)
      refine ⟨fun i ↦ {emb i}, fun i ↦ ⟨emb i, rfl⟩, fun i ↦
        @Connected.mk _ _ (fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have : a = b := ha.trans hb.symm; subst this; exact .refl _) ⟨⟨emb i, rfl⟩⟩,
        fun i j hij ↦ Set.disjoint_singleton.mpr (fun h ↦ hij (hemb_inj h)),
        fun i j hij ↦ ⟨emb i, rfl, emb j, rfl, hall (emb i) (emb j) (fun h ↦ hij (hemb_inj h))⟩⟩
    exact (isWagnerPlanar_iff G).mp hpl |>.1 hK5
  obtain ⟨u, v, huv, hnadj⟩ := hnot_top
  have hcut_ex : ∃ S : Set V, IsVertexCut G S := by
    refine ⟨({u, v} : Set V)ᶜ, ?_⟩
    rw [isVertexCut_iff]
    intro hpre
    have hu : u ∈ (({u, v} : Set V)ᶜ)ᶜ := by simp
    have hv : v ∈ (({u, v} : Set V)ᶜ)ᶜ := by simp
    obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨v, hv⟩
    cases p with
    | nil => exact huv rfl
    | @cons _ b _ hab _ =>
      have hab' : G.Adj u b.1 := hab
      have hb : b.1 = u ∨ b.1 = v := by simpa using b.2
      rcases hb with hbu | hbv
      · rw [hbu] at hab'; exact G.loopless.irrefl u hab'
      · rw [hbv] at hab'; exact hnadj hab'
  let _ : Fintype (Set V) := Fintype.ofFinite (Set V)
  let Cuts : Finset (Set V) := Finset.univ.filter fun T ↦ IsVertexCut G T
  have hneC : Cuts.Nonempty := by
    rcases hcut_ex with ⟨S, hS⟩; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image Cuts (fun T ↦ T.ncard) hneC
  have hmin : IsMinVertexCut G S :=
    isMinVertexCut_iff.mpr ⟨(Finset.mem_filter.mp hSmem).2, fun T hT ↦ by
      rw [← (Set.toFinite S).cast_ncard_eq, ← (Set.toFinite T).cast_ncard_eq]
      exact_mod_cast hSmin T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)⟩
  obtain ⟨C₀, hch₀, hnfac₀, hVC₀⟩ := lem_make_chordless h3 M hmin
  refine ⟨⟨C₀, hch₀, hnfac₀⟩, ?_⟩
  have hgen := thm_kappa_radial_general h3 M
  have hle : (⨅ (C : List (V ⊕ Face M)) (_ : IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C),
      ((C.length / 2 : ℕ) : ENat)) ≤ ENat.card V - 1 := by
    have hlen : C₀.length / 2 = S.ncard := by
      rw [← hVC₀]
      have := radial_cycle_length_eq_two_mul_ncard M (isGChordlessCycle_iff.mp hch₀).1
      omega
    calc (⨅ (C : List (V ⊕ Face M)) (_ : IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C),
            ((C.length / 2 : ℕ) : ENat))
        ≤ ((C₀.length / 2 : ℕ) : ENat) := iInf₂_le C₀ ⟨hch₀, hnfac₀⟩
      _ = S.encard := by rw [hlen, (Set.toFinite S).cast_ncard_eq]
      _ = G.vertexConnectivity := hmin.encard_eq_vertexConnectivity
      _ ≤ ENat.card V - 1 := SimpleGraph.vertexConnectivity_le_card_sub_one
  rw [hgen, min_eq_right hle]

/-- **Counterexample for `K_4` (`thm:kappa-radial`, `main.tex:429-436`)**: `K_4` is a planar
`3`-vertex-connected graph with vertex connectivity `3`, yet in any planar map `M` on `K_4`,
there is NO `G`-chordless non-`G`-facial cycle in `Λ(K_4)` (so the unguarded infimum is `⊤ ≠ 3`). -/
theorem counterexample_kappa_radial_K4 :
    ∃ M : PlanarMap (completeGraph (Fin 4)),
      (completeGraph (Fin 4)).IsVertexConnected 3 ∧
      (completeGraph (Fin 4)).vertexConnectivity = 3 ∧
      ∀ C : List (Fin 4 ⊕ Face M), ¬ (IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C) := by
  obtain ⟨M⟩ := exists_planarMap_completeGraph_fin4
  have h3 : (completeGraph (Fin 4)).IsVertexConnected 3 := by
    rw [show completeGraph (Fin 4) = ⊤ from rfl, isVertexConnected_top_iff,
      ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  have h2 : (completeGraph (Fin 4)).IsVertexConnected 2 := h3.anti (by decide)
  have hκ : (completeGraph (Fin 4)).vertexConnectivity = 3 := by
    rw [show completeGraph (Fin 4) = ⊤ from rfl, vertexConnectivity_top,
      ENat.card_eq_coe_natCard, Nat.card_fin]
    rfl
  refine ⟨M, h3, hκ, fun C ⟨hch, hnfac⟩ ↦ ?_⟩
  have hcut : IsVertexCut (completeGraph (Fin 4)) (radialVerts C) :=
    lem_cycle_to_cut h2 M hch hnfac
  rw [isVertexCut_iff] at hcut
  apply hcut
  intro ⟨a, ha⟩ ⟨b, hb⟩
  by_cases hab : a = b
  · subst hab; exact .refl _
  · exact Adj.reachable (G := (completeGraph (Fin 4)).induce (radialVerts C)ᶜ) hab

end KappaRadial

end Papers.arxiv_2607_13677
