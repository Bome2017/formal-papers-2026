module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Pak, Daniel Soskin, "Quantum
   determinants in polynomial time", arXiv:2607.13186 (v1), https://arxiv.org/abs/2607.13186v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13186.Factorization

/-!
# Cayley–Moore Determinantal and Permanental Equalities

This module formalizes the Konvalinka–Pak bijective proof of the Cayley–Moore determinantal and
permanental equalities for right-quantum, antisymmetric right-quantum, $\mathbf{q}$-right-quantum,
and biparameter $(\mathbf{p}, \mathbf{q})$-right-quantum matrices under standard Lean axioms.

## Main declarations

- `BalancedSeq`, `BalancedSeq.colWord`, `BalancedSeq.rowWord`, `BalancedSeq.arcs`,
  `BalancedSeq.rank`, `BalancedSeq.sign`: balanced sequences of length $n$, represented as pairs
  `(colOrder, σ)` of permutations on `Fin n`.
- `pOrder`, `IsOSeq`, `IsPSeq`, `IsQSeq`, `OSeq`, `PSeq`, `QSeq`, `QSeqNonP`, `QSeqNonO`:
  $o$-sequences (rank $0$), $p$-sequences (canonical cycle-decomposition order), and intermediate
  $q$-sequences.
- `psiMap`, `partnerInvolution`: the Konvalinka–Pak rank-raising bijection
  $\Psi : Q_n \setminus P_n \simeq Q_n \setminus O_n$ (with rightmost-descent inverse) and the
  fixed-point-free partner involution on $Q_n \setminus P_n$.
- `mdetBiparam_eq_cdetQ_of_isBiparamRQMatrix`: biparameter Cayley–Moore equality
  $\mathrm{Mdet}_{\mathbf{p},\mathbf{q}}(M) = \mathrm{Cdet}_{\mathbf{q}}(M)$ for any
  $(\mathbf{p}, \mathbf{q})$-RQ matrix with everywhere-nonzero $\mathbf{q}$.
- `cdetQ_eq_mdetQ_of_isQRQMatrix`, `cdetQ_eq_mdetQ_qrqGenMatrix`: Theorem `t:cyc-rqij`
  (= Lemma `lem:C-M-det`), $\mathrm{Cdet}_{\mathbf{q}}(M) = \mathrm{Mdet}_{\mathbf{q}}(M)$.
- `cdet_eq_mdet_of_isRQMatrix`, `cdet_eq_mdet_rqGenMatrix`: Lemma `t:cyc-rq`,
  $\mathrm{Cdet}(M) = \mathrm{Mdet}(M)$ over an arbitrary ring.
- `cper_eq_mper_of_isARQMatrix`, `cper_eq_mper_arqGenMatrix`:
  $\mathrm{Cper}(M) = \mathrm{Mper}(M)$ for antisymmetric right-quantum matrices over an
  arbitrary ring.

## Source correspondence

Formalizes `arXiv:2607.13186v1` (`main.tex`):
- Subsection `ss:cyc-rq` (`main.tex:2359-2506`): balanced sequences, rank, $o$-, $p$-, and
  $q$-sequences, bijection $\Psi$, partner pairing, and Lemma `t:cyc-rq`
  (`cdet_eq_mdet_of_isRQMatrix`).
- Subsection `ss:cyc-rqij` (`main.tex:2890-2944`): Theorem `t:cyc-rqij` (= Lemma `lem:C-M-det`,
  `cdetQ_eq_mdetQ_of_isQRQMatrix`), generalized to biparameter $(\mathbf{p}, \mathbf{q})$-RQ
  matrices (`mdetBiparam_eq_cdetQ_of_isBiparamRQMatrix`) and specialized at $q = -1$ over
  arbitrary rings (`cper_eq_mper_of_isARQMatrix`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_13186

/-! ### Longest common prefix and canonical cycle-decomposition prefix determinism -/

section PrefixDeterminism

/-- Length of the longest common prefix of two lists. -/
def lcpLen {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | a :: as, b :: bs => if a = b then lcpLen as bs + 1 else 0
  | _, _ => 0

lemma lcpLen_nil_left {α : Type*} [DecidableEq α] (l : List α) : lcpLen [] l = 0 := by rfl
lemma lcpLen_nil_right {α : Type*} [DecidableEq α] (l : List α) : lcpLen l [] = 0 := by
  cases l <;> rfl
lemma lcpLen_cons_cons {α : Type*} [DecidableEq α] (a b : α) (as bs : List α) :
    lcpLen (a :: as) (b :: bs) = if a = b then lcpLen as bs + 1 else 0 := by rfl

theorem lcpLen_le_left {α : Type*} [DecidableEq α] : ∀ (u v : List α), lcpLen u v ≤ u.length
  | [], _ | _ :: _, [] => Nat.zero_le _
  | a :: as, b :: bs => by
    rw [lcpLen_cons_cons]; split_ifs
    · exact Nat.succ_le_succ (lcpLen_le_left as bs)
    · exact Nat.zero_le _

theorem lcpLen_le_right {α : Type*} [DecidableEq α] : ∀ (u v : List α), lcpLen u v ≤ v.length
  | [], _ | _ :: _, [] => Nat.zero_le _
  | a :: as, b :: bs => by
    rw [lcpLen_cons_cons]; split_ifs
    · exact Nat.succ_le_succ (lcpLen_le_right as bs)
    · exact Nat.zero_le _

theorem take_lcpLen_eq {α : Type*} [DecidableEq α] :
    ∀ (u v : List α), u.take (lcpLen u v) = v.take (lcpLen u v)
  | [], _ => by simp [lcpLen_nil_left]
  | _ :: _, [] => by simp [lcpLen_nil_right]
  | a :: as, b :: bs => by
    rw [lcpLen_cons_cons]; split_ifs with h
    · subst h; simp [take_lcpLen_eq as bs]
    · simp

theorem getElem_lcpLen_ne {α : Type*} [DecidableEq α] :
    ∀ (u v : List α) (_ : lcpLen u v < u.length) (_ : lcpLen u v < v.length),
      u[lcpLen u v] ≠ v[lcpLen u v]
  | [], _, hu, _ => by simp at hu
  | _ :: _, [], _, hv => by simp at hv
  | a :: as, b :: bs, hu, hv => by
    by_cases h : a = b
    · subst h
      simpa [lcpLen_cons_cons] using getElem_lcpLen_ne as bs
        (by simpa [lcpLen_cons_cons] using hu) (by simpa [lcpLen_cons_cons] using hv)
    · simp [lcpLen_cons_cons, h]

theorem lcpLen_eq_of_take_eq_of_ne {α : Type*} [DecidableEq α] :
    ∀ (u v : List α) (k : ℕ) (_ : k < u.length) (_ : k < v.length),
      u.take k = v.take k → u[k] ≠ v[k] → lcpLen u v = k
  | [], _, _, hu, _, _, _ => by simp at hu
  | _ :: _, [], _, _, hv, _, _ => by simp at hv
  | _ :: _, _ :: _, 0, _, _, _, hne => by
    simp only [List.getElem_cons_zero] at hne; simp [lcpLen_cons_cons, hne]
  | _ :: as, _ :: bs, k + 1, hu, hv, htake, hne => by
    obtain ⟨rfl, htail⟩ := List.cons.inj (by simpa using htake)
    simp only [List.getElem_cons_succ] at hne
    simpa [lcpLen_cons_cons] using lcpLen_eq_of_take_eq_of_ne as bs k
      (by simpa using hu) (by simpa using hv) htail hne

theorem lcpLen_eq_length_iff {α : Type*} [DecidableEq α] :
    ∀ {u v : List α}, u.length = v.length → (lcpLen u v = u.length ↔ u = v)
  | [], [], _ => by simp [lcpLen_nil_left]
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    rw [lcpLen_cons_cons, List.length_cons]
    by_cases hab : a = b
    · subst hab; simpa using lcpLen_eq_length_iff (by simpa using h)
    · simp [hab]

theorem le_lcpLen_of_take_eq {α : Type*} [DecidableEq α] :
    ∀ {u v : List α} {k : ℕ}, k ≤ u.length → k ≤ v.length → u.take k = v.take k → k ≤ lcpLen u v
  | _, _, 0, _, _, _ => Nat.zero_le _
  | [], _, _ + 1, hu, _, _ => by simp at hu
  | _ :: _, [], _ + 1, _, hv, _ => by simp at hv
  | _ :: as, _ :: bs, _ + 1, hu, hv, htake => by
    obtain ⟨rfl, htail⟩ := List.cons.inj (by simpa using htake)
    simpa [lcpLen_cons_cons] using Nat.succ_le_succ
      (le_lcpLen_of_take_eq (by simpa using hu) (by simpa using hv) htail)

private theorem clow_list_split_at {n : ℕ} :
    ∀ (cs : List (Clow n)) (k : ℕ), k < (cs.map Clow.verts).flatten.length →
      ∃ preC postC : List (Clow n), ∃ (c : Clow n) (r : ℕ),
        cs = preC ++ c :: postC ∧ r < c.verts.length ∧
          k = (preC.map Clow.verts).flatten.length + r
  | [], _, hk => by simp at hk
  | c :: cs, k, hk => by
    simp only [List.map_cons, List.flatten_cons, List.length_append] at hk
    by_cases hlt : k < c.verts.length
    · exact ⟨[], cs, c, k, rfl, hlt, by simp⟩
    · obtain ⟨preC, postC, d, r, hcs, hr, hkeq⟩ :=
        clow_list_split_at cs (k - c.verts.length) (by omega)
      refine ⟨c :: preC, postC, d, r, by rw [hcs]; rfl, hr, ?_⟩
      simp only [List.map_cons, List.flatten_cons, List.length_append]; omega

private theorem length_flatten_map_muWord {n : ℕ} (cs : List (Clow n)) :
    (cs.map Clow.muWord).flatten.length = (cs.map Clow.verts).flatten.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, Clow.length_muWord,
      Clow.len_def]

private theorem getElem_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by subst h; rfl

private theorem lambdaWord_permEquivCycleDecomp_step {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k + 1 < n) :
    let L := (permEquivCycleDecomp n σ).1.1.lambdaWord
    have hL : L.length = n :=
      (permEquivCycleDecomp n σ).1.1.length_lambdaWord.trans (permEquivCycleDecomp n σ).1.2
    (σ (L[k]'(by omega)) ∉ L.take (k + 1) → L[k + 1]'(by omega) = σ (L[k]'(by omega))) ∧
    (σ (L[k]'(by omega)) ∈ L.take (k + 1) →
      L[k + 1]'(by omega) ∉ L.take (k + 1) ∧
        ∀ y : Fin n, y ∉ L.take (k + 1) → L[k + 1]'(by omega) ≤ y) := by
  intro L hL
  set D := permEquivCycleDecomp n σ
  have hL_eq : L = (D.1.1.clows.map Clow.verts).flatten := by
    dsimp only [L]; rw [ClowSeq.lambdaWord_def]; rfl
  have hnodup : L.Nodup := D.2
  have hperm : L.Perm (List.finRange n) := perm_lambdaWord_permEquivCycleDecomp σ
  obtain ⟨preC, postC, c, r, hclows, hr, hkeq⟩ :=
    clow_list_split_at D.1.1.clows k (by rw [← hL_eq, hL]; omega)
  set off := (preC.map Clow.verts).flatten.length
  have hL_split : L = (preC.map Clow.verts).flatten ++ c.verts ++
      (postC.map Clow.verts).flatten := by
    rw [hL_eq, hclows, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
      List.append_assoc]
  have hmu_split : D.1.1.muWord = (preC.map Clow.muWord).flatten ++ c.muWord ++
      (postC.map Clow.muWord).flatten := by
    rw [ClowSeq.muWord_def, hclows, List.map_append, List.map_cons, List.flatten_append,
      List.flatten_cons, List.append_assoc]
  have hLk : L[k]'(by omega) = c.verts[r] := by
    rw [getElem_eq_of_eq hL_split _ (by rw [← hL_split]; omega),
      List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  have hσLk : σ (L[k]'(by omega)) =
      c.muWord[r]'(by rw [Clow.length_muWord, Clow.len_def]; exact hr) := by
    have hmu_eq : D.1.1.muWord = L.map σ := muWord_permEquivCycleDecomp σ
    have hoff_mu : (preC.map Clow.muWord).flatten.length = off := length_flatten_map_muWord preC
    have hclen : c.muWord.length = c.verts.length := by rw [Clow.length_muWord, Clow.len_def]
    rw [← List.getElem_map σ (l := L) (i := k) (h := by simp [hL]; omega),
      ← getElem_eq_of_eq hmu_eq (by rw [hmu_eq]; simp [hL]; omega) _,
      getElem_eq_of_eq hmu_split _ (by rw [← hmu_split, hmu_eq]; simp [hL]; omega),
      List.getElem_append_left (by simp only [List.length_append, hoff_mu, hclen]; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  have hLk1_notMem : L[k + 1]'(by omega) ∉ L.take (k + 1) := fun hmem ↦ by
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    simp only [List.length_take, lt_inf_iff] at hj
    have := hnodup.getElem_inj_iff.mp (List.getElem_take.symm.trans hjeq); omega
  by_cases hr1 : r + 1 < c.verts.length
  · have hLk1 : L[k + 1]'(by omega) = c.verts[r + 1] := by
      rw [getElem_eq_of_eq hL_split _ (by rw [← hL_split]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]
      congr 1; omega
    have hcmur : c.muWord[r]'(by rw [Clow.length_muWord, Clow.len_def]; exact hr) =
        c.verts[r + 1] := by
      rw [getElem_eq_of_eq (Clow.muWord_def c) _
        (by rw [← Clow.muWord_def, Clow.length_muWord, Clow.len_def]; exact hr),
        List.getElem_append_left (by rw [List.length_tail]; omega), List.getElem_tail]
    have hσeq : σ (L[k]'(by omega)) = L[k + 1]'(by omega) := by rw [hσLk, hcmur, hLk1]
    exact ⟨fun _ ↦ hσeq.symm, fun hmem ↦ absurd (hσeq ▸ hmem) hLk1_notMem⟩
  · have hcmur : c.muWord[r]'(by rw [Clow.length_muWord, Clow.len_def]; exact hr) = c.head := by
      rw [getElem_eq_of_eq (Clow.muWord_def c) _
        (by rw [← Clow.muWord_def, Clow.length_muWord, Clow.len_def]; exact hr),
        List.getElem_append_right (by rw [List.length_tail]; omega)]
      simp [show c.verts.tail.length = r by rw [List.length_tail]; omega]
    have hLoff : L[off]'(by omega) = c.head := by
      rw [getElem_eq_of_eq hL_split _ (by rw [← hL_split]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right le_rfl, ← c.verts_getElem_zero]
      congr 1; exact Nat.sub_self _
    have hσmem : σ (L[k]'(by omega)) ∈ L.take (k + 1) := by
      rw [hσLk, hcmur, ← hLoff]
      have hoff_lt : off < (L.take (k + 1)).length := by simp [hL]; omega
      exact (List.getElem_take (h := hoff_lt) : (L.take (k + 1))[off]'hoff_lt = L[off]'(by omega)) ▸
        List.getElem_mem hoff_lt
    refine ⟨fun hnot ↦ absurd hσmem hnot, fun _ ↦ ⟨hLk1_notMem, fun y hy ↦ ?_⟩⟩
    have hdrop_eq : L.drop (k + 1) = (postC.map Clow.verts).flatten := by
      have hlen_eq : ((preC.map Clow.verts).flatten ++ c.verts).length = k + 1 := by
        simp only [List.length_append]; omega
      rw [hL_split, List.drop_append, ← hlen_eq, List.drop_length, Nat.sub_self, List.drop_zero,
        List.nil_append]
    cases postC with
    | nil =>
      have : L.length = k + 1 := by
        rw [hL_split]; simp only [List.map_nil, List.flatten_nil, List.append_nil,
          List.length_append]; omega
      omega
    | cons c' restC =>
      have hLk1 : L[k + 1]'(by omega) = c'.head := by
        have hdrop' : L.drop (k + 1) = c'.verts ++ (restC.map Clow.verts).flatten := hdrop_eq
        rw [← (by simp [List.getElem_drop] : (L.drop (k + 1))[0]'(by simp [hL]; omega) =
          L[k + 1]'(by omega)),
          getElem_eq_of_eq hdrop' _ (by simp only [List.length_append]
                                        exact Nat.lt_add_right _ c'.len_pos),
          List.getElem_append_left c'.len_pos, c'.verts_getElem_zero]
      have hy_mem_drop : y ∈ L.drop (k + 1) := by
        have hyL : y ∈ L := hperm.mem_iff.mpr (List.mem_finRange y)
        rw [← List.take_append_drop (k + 1) L, List.mem_append] at hyL
        exact hyL.resolve_left hy
      rw [hdrop_eq, List.mem_flatten] at hy_mem_drop
      obtain ⟨vs, hvs, hyv⟩ := hy_mem_drop
      obtain ⟨c'', hc'', rfl⟩ := List.mem_map.mp hvs
      rw [hLk1]
      rcases List.mem_cons.mp hc'' with rfl | hc''_rest
      · exact c''.head_le_of_mem y hyv
      · have hpw := D.1.1.heads_strictMono
        rw [hclows, List.map_append, List.map_cons, List.map_cons, List.pairwise_append] at hpw
        have hlt := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw.2.1).2).1 c''.head
          (List.mem_map_of_mem hc''_rest)
        exact hlt.le.trans (c''.head_le_of_mem y hyv)

/-- If two permutations `σ₁` and `σ₂` agree on the first `x` entries of the canonical
cycle-decomposition word of `σ₁`, then their canonical cycle-decomposition words agree on the
first `x + 1` entries. -/
theorem take_succ_lambdaWord_permEquivCycleDecomp_eq {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    {x : ℕ} (hx : x < n)
    (hagree : ∀ a ∈ (permEquivCycleDecomp n σ₁).1.1.lambdaWord.take x, σ₁ a = σ₂ a) :
    (permEquivCycleDecomp n σ₁).1.1.lambdaWord.take (x + 1) =
      (permEquivCycleDecomp n σ₂).1.1.lambdaWord.take (x + 1) := by
  set L₁ := (permEquivCycleDecomp n σ₁).1.1.lambdaWord
  set L₂ := (permEquivCycleDecomp n σ₂).1.1.lambdaWord
  have hL₁ : L₁.length = n :=
    (permEquivCycleDecomp n σ₁).1.1.length_lambdaWord.trans (permEquivCycleDecomp n σ₁).1.2
  have hL₂ : L₂.length = n :=
    (permEquivCycleDecomp n σ₂).1.1.length_lambdaWord.trans (permEquivCycleDecomp n σ₂).1.2
  suffices hrec : ∀ m, m ≤ x → L₁.take (m + 1) = L₂.take (m + 1) from hrec x le_rfl
  intro m; induction m with
  | zero =>
    intro _
    obtain ⟨t₁, ht₁, _⟩ := head_first_permEquivCycleDecomp (by omega) σ₁
    obtain ⟨t₂, ht₂, _⟩ := head_first_permEquivCycleDecomp (by omega) σ₂
    dsimp only [L₁, L₂]; rw [ht₁, ht₂]; rfl
  | succ k ih =>
    intro hk
    have hprev : L₁.take (k + 1) = L₂.take (k + 1) := ih (by omega)
    have hLk_eq : L₁[k]'(by omega) = L₂[k]'(by omega) := by
      have := getElem_eq_of_eq hprev (i := k) (by simp [hL₁]; omega) (by simp [hL₂]; omega)
      simpa only [List.getElem_take] using this
    have hLk_mem : L₁[k]'(by omega) ∈ L₁.take x := by
      have hk_x : k < (L₁.take x).length := by simp [hL₁]; omega
      exact (List.getElem_take (h := hk_x) : (L₁.take x)[k]'hk_x = L₁[k]'(by omega)) ▸
        List.getElem_mem hk_x
    have hσeq : σ₁ (L₁[k]'(by omega)) = σ₂ (L₂[k]'(by omega)) :=
      hLk_eq ▸ hagree _ hLk_mem
    have hstep₁ := lambdaWord_permEquivCycleDecomp_step σ₁ k (by omega)
    have hstep₂ := lambdaWord_permEquivCycleDecomp_step σ₂ k (by omega)
    have hnext : L₁[k + 1]'(by omega) = L₂[k + 1]'(by omega) := by
      by_cases hmem : σ₁ (L₁[k]'(by omega)) ∈ L₁.take (k + 1)
      · obtain ⟨hnot₁, hmin₁⟩ := hstep₁.2 hmem
        obtain ⟨hnot₂, hmin₂⟩ := hstep₂.2 (by rwa [← hσeq, ← hprev])
        exact le_antisymm (hmin₁ _ (hprev ▸ hnot₂)) (hmin₂ _ (hprev.symm ▸ hnot₁))
      · rw [hstep₁.1 hmem, hstep₂.1 (by rwa [← hσeq, ← hprev]), hσeq]
    rw [List.take_succ_eq_append_getElem (by omega : k + 1 < L₁.length),
      List.take_succ_eq_append_getElem (by omega : k + 1 < L₂.length), hprev, hnext]

end PrefixDeterminism

/-! ### Balanced sequences, rank, and `o`-, `p`-, and `q`-sequences -/

section BalancedSequences

/-- A balanced sequence of length `n`: a pair `(colOrder, σ)` of permutations of `Fin n`,
representing the step sequence `(colOrder k, σ (colOrder k))` for `k = 0, ..., n - 1`. -/
abbrev BalancedSeq (n : ℕ) : Type := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

/-- Column-order word `(i_1, ..., i_n)` of a balanced sequence. -/
def BalancedSeq.colWord {n : ℕ} (α : BalancedSeq n) : List (Fin n) := List.ofFn α.1
lemma BalancedSeq.colWord_def {n : ℕ} (α : BalancedSeq n) : α.colWord = List.ofFn α.1 := by rfl
@[simp] theorem BalancedSeq.length_colWord {n : ℕ} (α : BalancedSeq n) :
    α.colWord.length = n := by rw [colWord_def, List.length_ofFn]
@[simp] theorem BalancedSeq.getElem_colWord {n : ℕ} (α : BalancedSeq n) (i : ℕ)
    (hi : i < α.colWord.length) : α.colWord[i] = α.1 ⟨i, by simpa using hi⟩ := by
  simp [colWord_def]
theorem BalancedSeq.nodup_colWord {n : ℕ} (α : BalancedSeq n) : α.colWord.Nodup := by
  rw [colWord_def, List.ofFn_eq_map]; exact (List.nodup_finRange n).map α.1.injective

theorem BalancedSeq.perm_colWord {n : ℕ} (α : BalancedSeq n) :
    α.colWord.Perm (List.finRange n) := by
  rw [List.perm_iff_count]; intro x
  have hx : x ∈ α.colWord := by
    rw [colWord_def, List.mem_ofFn]; exact ⟨α.1.symm x, α.1.apply_symm_apply x⟩
  rw [List.count_eq_one_of_mem α.nodup_colWord hx,
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange x)]

/-- Row-ending word `(j_1, ..., j_n) = (σ i_1, ..., σ i_n)` of a balanced sequence. -/
def BalancedSeq.rowWord {n : ℕ} (α : BalancedSeq n) : List (Fin n) :=
  List.ofFn (fun k : Fin n ↦ α.2 (α.1 k))
lemma BalancedSeq.rowWord_def {n : ℕ} (α : BalancedSeq n) :
    α.rowWord = List.ofFn (fun k : Fin n ↦ α.2 (α.1 k)) := by rfl
theorem BalancedSeq.rowWord_eq_map_colWord {n : ℕ} (α : BalancedSeq n) :
    α.rowWord = α.colWord.map α.2 := by rw [rowWord_def, colWord_def, List.map_ofFn]; rfl
@[simp] theorem BalancedSeq.length_rowWord {n : ℕ} (α : BalancedSeq n) :
    α.rowWord.length = n := by rw [rowWord_def, List.length_ofFn]

/-- Directed arc list `((i_1, j_1), ..., (i_n, j_n))` of a balanced sequence. -/
def BalancedSeq.arcs {n : ℕ} (α : BalancedSeq n) : List (Fin n × Fin n) :=
  List.zip α.colWord α.rowWord
lemma BalancedSeq.arcs_def {n : ℕ} (α : BalancedSeq n) :
    α.arcs = List.zip α.colWord α.rowWord := by rfl

/-- Rank of a balanced sequence: inversion number `inv(i_1, ..., i_n)` of its column order. -/
def BalancedSeq.rank {n : ℕ} (α : BalancedSeq n) : ℕ := α.colWord.wordInvCount
lemma BalancedSeq.rank_def {n : ℕ} (α : BalancedSeq n) : α.rank = α.colWord.wordInvCount := by rfl

/-- Permutation sign of a balanced sequence. -/
def BalancedSeq.sign {n : ℕ} (α : BalancedSeq n) : ℤˣ := Equiv.Perm.sign α.2
lemma BalancedSeq.sign_def {n : ℕ} (α : BalancedSeq n) : α.sign = Equiv.Perm.sign α.2 := by rfl

/-- Canonical cycle-decomposition column order `pOrder σ` associated to `σ : Equiv.Perm (Fin n)`. -/
noncomputable def pOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let D := permEquivCycleDecomp n σ
  have hlen : D.1.1.lambdaWord.length = n := D.1.1.length_lambdaWord.trans D.1.2
  Equiv.ofBijective (fun i : Fin n ↦ D.1.1.lambdaWord[i.val]'(i.isLt.trans_eq hlen.symm))
    (Finite.injective_iff_bijective.mp fun _ _ h ↦ Fin.ext (D.2.getElem_inj_iff.mp h))

theorem ofFn_pOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    List.ofFn (pOrder σ) = (permEquivCycleDecomp n σ).1.1.lambdaWord := by
  have hlen : (permEquivCycleDecomp n σ).1.1.lambdaWord.length = n :=
    (permEquivCycleDecomp n σ).1.1.length_lambdaWord.trans (permEquivCycleDecomp n σ).1.2
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_
  simp only [List.getElem_ofFn, pOrder, Equiv.ofBijective_apply]

theorem pOrder_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pOrder σ i = (permEquivCycleDecomp n σ).1.1.lambdaWord[i.val]'(by
      rw [(permEquivCycleDecomp n σ).1.1.length_lambdaWord, (permEquivCycleDecomp n σ).1.2]
      exact i.isLt) := by rfl

/-- An $o$-sequence is a balanced sequence with columns in strictly increasing order
(`colOrder = 1`). -/
def IsOSeq {n : ℕ} (α : BalancedSeq n) : Prop := α.1 = 1
lemma isOSeq_def {n : ℕ} (α : BalancedSeq n) : IsOSeq α = (α.1 = 1) := by rfl
@[simp] theorem isOSeq_iff {n : ℕ} (α : BalancedSeq n) : IsOSeq α ↔ α.1 = 1 := by rfl

theorem isOSeq_iff_colWord {n : ℕ} (α : BalancedSeq n) :
    IsOSeq α ↔ α.colWord = List.finRange n := by
  rw [isOSeq_iff, BalancedSeq.colWord_def]
  refine ⟨fun h ↦ h ▸ List.ofFn_id n, fun h ↦ Equiv.ext fun i ↦ ?_⟩
  have hget := congrArg (fun l : List (Fin n) ↦ l[i.val]?) h
  simpa [List.getElem?_eq_getElem, i.isLt] using hget

theorem isOSeq_iff_rank_eq_zero {n : ℕ} (α : BalancedSeq n) :
    IsOSeq α ↔ α.rank = 0 := by
  rw [isOSeq_iff_colWord, BalancedSeq.rank_def, List.wordInvCount_eq_zero_iff]
  exact ⟨fun h ↦ h ▸ (List.pairwise_lt_finRange n).imp le_of_lt,
    fun h ↦ α.perm_colWord.eq_of_pairwise' h ((List.pairwise_lt_finRange n).imp le_of_lt)⟩

/-- A $p$-sequence is a balanced sequence ordered according to the canonical cycle decomposition
of its permutation (`colOrder = pOrder σ`). -/
def IsPSeq {n : ℕ} (α : BalancedSeq n) : Prop := α.1 = pOrder α.2
lemma isPSeq_def {n : ℕ} (α : BalancedSeq n) : IsPSeq α = (α.1 = pOrder α.2) := by rfl
@[simp] theorem isPSeq_iff {n : ℕ} (α : BalancedSeq n) : IsPSeq α ↔ α.1 = pOrder α.2 := by rfl

theorem isPSeq_iff_colWord {n : ℕ} (α : BalancedSeq n) :
    IsPSeq α ↔ α.colWord = (permEquivCycleDecomp n α.2).1.1.lambdaWord := by
  rw [isPSeq_iff, BalancedSeq.colWord_def, ← ofFn_pOrder α.2]
  refine ⟨fun h ↦ by rw [h], fun h ↦ Equiv.ext fun i ↦ ?_⟩
  have hget := congrArg (fun l : List (Fin n) ↦ l[i.val]?) h
  simpa only [List.getElem?_eq_getElem, List.length_ofFn, i.isLt, List.getElem_ofFn,
    Option.some.injEq] using hget

/-- Length of the longest common prefix of `α.colWord` with the canonical $p$-word of `α.2`. -/
noncomputable def pPrefixLen {n : ℕ} (α : BalancedSeq n) : ℕ :=
  lcpLen α.colWord (List.ofFn (pOrder α.2))
lemma pPrefixLen_def {n : ℕ} (α : BalancedSeq n) :
    pPrefixLen α = lcpLen α.colWord (List.ofFn (pOrder α.2)) := by rfl
theorem pPrefixLen_le {n : ℕ} (α : BalancedSeq n) : pPrefixLen α ≤ n :=
  (lcpLen_le_left _ _).trans_eq α.length_colWord

theorem pPrefixLen_eq_n_iff {n : ℕ} (α : BalancedSeq n) : pPrefixLen α = n ↔ IsPSeq α := by
  rw [pPrefixLen_def, isPSeq_iff_colWord, ← ofFn_pOrder α.2]
  simpa only [BalancedSeq.length_colWord] using
    lcpLen_eq_length_iff (u := α.colWord) (v := List.ofFn (pOrder α.2)) (by simp)

theorem pPrefixLen_lt_of_not_isPSeq {n : ℕ} {α : BalancedSeq n} (h : ¬ IsPSeq α) :
    pPrefixLen α < n :=
  lt_of_le_of_ne (pPrefixLen_le α) (mt (pPrefixLen_eq_n_iff α).mp h)

/-- A $q$-sequence is a balanced sequence whose suffix after its longest $p$-prefix `x` (when
`x < n`) is obtained from a strictly increasing suffix by moving the next required $p$-entry
`pOrder α.2 ⟨x, hx⟩` leftward past smaller elements. -/
def IsQSeq {n : ℕ} (α : BalancedSeq n) : Prop :=
  ∀ hx : pPrefixLen α < n, ∃ u v : List (Fin n),
    α.colWord.drop (pPrefixLen α) = u ++ pOrder α.2 ⟨pPrefixLen α, hx⟩ :: v ∧
    (u ++ v).Pairwise (· < ·) ∧ ∀ z ∈ u, z < pOrder α.2 ⟨pPrefixLen α, hx⟩

lemma isQSeq_def {n : ℕ} (α : BalancedSeq n) :
    IsQSeq α = ∀ hx : pPrefixLen α < n, ∃ u v : List (Fin n),
      α.colWord.drop (pPrefixLen α) = u ++ pOrder α.2 ⟨pPrefixLen α, hx⟩ :: v ∧
      (u ++ v).Pairwise (· < ·) ∧ ∀ z ∈ u, z < pOrder α.2 ⟨pPrefixLen α, hx⟩ := by rfl

/-- Every $p$-sequence is a $q$-sequence. -/
theorem IsPSeq.isQSeq {n : ℕ} {α : BalancedSeq n} (h : IsPSeq α) : IsQSeq α :=
  fun hx ↦ absurd ((pPrefixLen_eq_n_iff α).mpr h) hx.ne

private theorem mem_drop_of_take_eq {n : ℕ} (α : BalancedSeq n) {x : ℕ} (hx : x < n)
    (htake : α.colWord.take x = (List.ofFn (pOrder α.2)).take x) :
    pOrder α.2 ⟨x, hx⟩ ∈ α.colWord.drop x := by
  have ht_all : pOrder α.2 ⟨x, hx⟩ ∈ α.colWord :=
    α.perm_colWord.mem_iff.mpr (List.mem_finRange _)
  rw [← List.take_append_drop x α.colWord, List.mem_append] at ht_all
  refine ht_all.resolve_left fun hmem ↦ ?_
  rw [htake] at hmem
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  simp only [List.length_take, List.length_ofFn, lt_inf_iff] at hj
  rw [List.getElem_take, List.getElem_ofFn] at hjeq
  have := congrArg Fin.val ((pOrder α.2).injective hjeq); dsimp at this; omega

private theorem split_pairwise_lt {α : Type*} [LinearOrder α] {l : List α} {t : α}
    (hpw : l.Pairwise (· < ·)) (ht : t ∈ l) :
    ∃ u v : List α, l = u ++ t :: v ∧ (u ++ v).Pairwise (· < ·) ∧ ∀ z ∈ u, z < t := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ht
  rw [List.pairwise_append] at hpw
  obtain ⟨hu, htv, huv⟩ := hpw
  exact ⟨u, v, rfl, List.pairwise_append.mpr ⟨hu, (List.pairwise_cons.mp htv).2,
    fun a ha b hb ↦ huv a ha b (List.mem_cons_of_mem t hb)⟩,
    fun z hz ↦ huv z hz t List.mem_cons_self⟩

/-- Every $o$-sequence is a $q$-sequence. -/
theorem IsOSeq.isQSeq {n : ℕ} {α : BalancedSeq n} (h : IsOSeq α) : IsQSeq α := fun hx ↦
  split_pairwise_lt ((isOSeq_iff_colWord α).mp h ▸ (List.pairwise_lt_finRange n).drop)
    (mem_drop_of_take_eq α hx (take_lcpLen_eq _ _))

instance instDecidablePredIsOSeq {n : ℕ} : DecidablePred (@IsOSeq n) :=
  fun α ↦ inferInstanceAs (Decidable (α.1 = 1))

noncomputable instance instDecidablePredIsPSeq {n : ℕ} : DecidablePred (@IsPSeq n) :=
  fun α ↦ inferInstanceAs (Decidable (α.1 = pOrder α.2))

noncomputable instance instDecidablePredIsQSeq {n : ℕ} : DecidablePred (@IsQSeq n) :=
  fun _ ↦ Classical.dec _

/-- Subtype of $o$-sequences on `Fin n`. -/
abbrev OSeq (n : ℕ) : Type := {α : BalancedSeq n // IsOSeq α}
/-- Subtype of $p$-sequences on `Fin n`. -/
abbrev PSeq (n : ℕ) : Type := {α : BalancedSeq n // IsPSeq α}
/-- Subtype of $q$-sequences on `Fin n`. -/
abbrev QSeq (n : ℕ) : Type := {α : BalancedSeq n // IsQSeq α}
/-- Subtype of $q$-sequences that are not $p$-sequences ($Q_n \setminus P_n$). -/
abbrev QSeqNonP (n : ℕ) : Type := {α : BalancedSeq n // IsQSeq α ∧ ¬ IsPSeq α}
/-- Subtype of $q$-sequences that are not $o$-sequences ($Q_n \setminus O_n$). -/
abbrev QSeqNonO (n : ℕ) : Type := {α : BalancedSeq n // IsQSeq α ∧ ¬ IsOSeq α}

/-- Equivalence `OSeq n ≃ Equiv.Perm (Fin n)` forgetting the trivial column order `1`. -/
def oSeqEquivPerm (n : ℕ) : OSeq n ≃ Equiv.Perm (Fin n) where
  toFun α := α.1.2
  invFun σ := ⟨(1, σ), rfl⟩
  left_inv α := Subtype.ext (Prod.ext α.2.symm rfl)
  right_inv _ := rfl

/-- Equivalence `PSeq n ≃ Equiv.Perm (Fin n)` forgetting the canonical $p$-order. -/
noncomputable def pSeqEquivPerm (n : ℕ) : PSeq n ≃ Equiv.Perm (Fin n) where
  toFun α := α.1.2
  invFun σ := ⟨(pOrder σ, σ), rfl⟩
  left_inv α := Subtype.ext (Prod.ext α.2.symm rfl)
  right_inv _ := rfl

end BalancedSequences

/-! ### The Konvalinka–Pak rank-raising bijection `psiMap` -/

section KonvalinkaPakBijection

private def swapAdjPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (hd : d + 1 < n) :
    Equiv.Perm (Fin n) :=
  π * Equiv.swap ⟨d, by omega⟩ ⟨d + 1, hd⟩

private theorem swapAdjPerm_involutive {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (hd : d + 1 < n) :
    swapAdjPerm (swapAdjPerm π d hd) d hd = π := by simp [swapAdjPerm, mul_assoc]

private theorem ofFn_eq_take_cons_cons_drop {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ)
    (hd : d + 1 < n) :
    List.ofFn π =
      (List.ofFn π).take d ++ π ⟨d, by omega⟩ :: π ⟨d + 1, hd⟩ :: (List.ofFn π).drop (d + 2) := by
  conv_lhs =>
    rw [← List.take_append_drop d (List.ofFn π),
      List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
  simp

private theorem ofFn_swapAdjPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (hd : d + 1 < n) :
    List.ofFn (swapAdjPerm π d hd) =
      (List.ofFn π).take d ++ π ⟨d + 1, hd⟩ :: π ⟨d, by omega⟩ :: (List.ofFn π).drop (d + 2) := by
  refine List.ext_getElem (by simp; omega) fun i hi₁ _ ↦ ?_
  simp only [List.length_ofFn] at hi₁; rw [List.getElem_ofFn]
  have htake_len : ((List.ofFn π).take d).length = d := by simp; omega
  by_cases hlt : i < d
  · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_ofFn]
    have hne1 : (⟨i, hi₁⟩ : Fin n) ≠ ⟨d, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    have hne2 : (⟨i, hi₁⟩ : Fin n) ≠ ⟨d + 1, hd⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
    simp only [swapAdjPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · rw [List.getElem_append_right (by omega)]
    by_cases heq1 : i = d
    · subst heq1; simp [swapAdjPerm, htake_len]
    · by_cases heq2 : i = d + 1
      · subst heq2
        simp only [show d + 1 - ((List.ofFn π).take d).length = 1 by omega,
          List.getElem_cons_succ, List.getElem_cons_zero]
        exact by simp [swapAdjPerm]
      · simp only [show i - ((List.ofFn π).take d).length = (i - (d + 2)) + 2 by omega,
          List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
        have hne1 : (⟨i, hi₁⟩ : Fin n) ≠ ⟨d, by omega⟩ := fun h ↦ heq1 (congrArg Fin.val h)
        have hne2 : (⟨i, hi₁⟩ : Fin n) ≠ ⟨d + 1, hd⟩ := fun h ↦ heq2 (congrArg Fin.val h)
        simp only [swapAdjPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact congrArg π (Fin.ext (by simp; omega))

private theorem take_ofFn_swapAdjPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (d : ℕ) (hd : d + 1 < n) :
    (List.ofFn (swapAdjPerm π d hd)).take d = (List.ofFn π).take d := by
  rw [ofFn_swapAdjPerm, List.take_append_of_le_length (by simp; omega), List.take_take, min_self]

private theorem take_ofFn_swapAdjPerm_of_le {n : ℕ} (π : Equiv.Perm (Fin n)) {x d : ℕ}
    (hxd : x ≤ d) (hd : d + 1 < n) :
    (List.ofFn (swapAdjPerm π d hd)).take x = (List.ofFn π).take x := by
  simpa only [List.take_take, min_eq_left hxd] using
    congrArg (List.take x) (take_ofFn_swapAdjPerm π d hd)

private theorem getElem_ofFn_swapAdjPerm_of_lt {n : ℕ} (π : Equiv.Perm (Fin n)) {i d : ℕ}
    (hid : i < d) (hd : d + 1 < n) :
    (List.ofFn (swapAdjPerm π d hd))[i]'(by simp; omega) = π ⟨i, by omega⟩ := by
  rw [List.getElem_ofFn]
  have hne1 : (⟨i, by omega⟩ : Fin n) ≠ ⟨d, by omega⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
  have hne2 : (⟨i, by omega⟩ : Fin n) ≠ ⟨d + 1, hd⟩ := fun h ↦ by simp [Fin.ext_iff] at h; omega
  simp only [swapAdjPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private theorem wordInvCount_swap_adj {α : Type*} [LinearOrder α] (u v : List α)
    {x y : α} (hxy : x < y) :
    (u ++ y :: x :: v).wordInvCount = (u ++ x :: y :: v).wordInvCount + 1 := by
  have hhead : (y :: x :: v).wordInvCount = (x :: y :: v).wordInvCount + 1 := by
    simp only [List.wordInvCount_cons, List.countP_cons, decide_eq_true_eq, hxy, asymm hxy,
      ↓reduceIte]; omega
  have hcross : (u.map fun z ↦ (y :: x :: v).countP (· < z)) =
      (u.map fun z ↦ (x :: y :: v).countP (· < z)) :=
    List.map_congr_left fun z _ ↦ by simp only [List.countP_cons]; omega
  rw [List.wordInvCount_append, List.wordInvCount_append, hhead, hcross]; omega

/-- Index in `α.1.colWord` of the next required canonical $p$-entry
`pOrder α.1.2 ⟨pPrefixLen α.1, _⟩` for a non-$p$ $q$-sequence `α : QSeqNonP n`. -/
noncomputable def swapPos {n : ℕ} (α : QSeqNonP n) : ℕ :=
  (α.1.1.symm (pOrder α.1.2 ⟨pPrefixLen α.1, pPrefixLen_lt_of_not_isPSeq α.2.2⟩)).val

lemma swapPos_def {n : ℕ} (α : QSeqNonP n) :
    swapPos α =
      (α.1.1.symm (pOrder α.1.2 ⟨pPrefixLen α.1, pPrefixLen_lt_of_not_isPSeq α.2.2⟩)).val := by
  rfl

theorem swapPos_lt {n : ℕ} (α : QSeqNonP n) : swapPos α < n := by
  rw [swapPos_def]; exact Fin.isLt _

theorem colWord_getElem_swapPos {n : ℕ} (α : QSeqNonP n) :
    α.1.colWord[swapPos α]'(by simp [swapPos_lt]) =
      pOrder α.1.2 ⟨pPrefixLen α.1, pPrefixLen_lt_of_not_isPSeq α.2.2⟩ := by
  rw [BalancedSeq.getElem_colWord]
  simpa only [swapPos_def, Fin.eta] using
    α.1.1.apply_symm_apply (pOrder α.1.2 ⟨pPrefixLen α.1, pPrefixLen_lt_of_not_isPSeq α.2.2⟩)

private theorem nonNil_of_qSeq_drop {n : ℕ} {α : BalancedSeq n} {hx : pPrefixLen α < n}
    {u v : List (Fin n)}
    (hdrop : α.colWord.drop (pPrefixLen α) = u ++ pOrder α.2 ⟨pPrefixLen α, hx⟩ :: v) :
    u ≠ [] := fun hu_nil ↦ by
  subst hu_nil
  have hneq := getElem_lcpLen_ne α.colWord (List.ofFn (pOrder α.2))
    (by rw [← pPrefixLen_def, BalancedSeq.length_colWord]; exact hx)
    (by rw [← pPrefixLen_def, List.length_ofFn]; exact hx)
  have h0 : α.colWord[pPrefixLen α]'(by rw [BalancedSeq.length_colWord]; exact hx) =
      (List.ofFn (pOrder α.2))[pPrefixLen α]'(by rw [List.length_ofFn]; exact hx) := by
    have h1 := getElem_eq_of_eq (by simpa using hdrop :
      α.colWord.drop (pPrefixLen α) = pOrder α.2 ⟨pPrefixLen α, hx⟩ :: v)
      (i := 0) (by simp; omega) (by simp)
    simpa [List.getElem_drop] using h1
  exact hneq (by simpa only [← pPrefixLen_def] using h0)

private theorem qSeqNonP_decomp {n : ℕ} (α : QSeqNonP n) :
    pPrefixLen α.1 < swapPos α ∧
    ∃ u₀ v : List (Fin n),
      u₀.length = swapPos α - 1 - pPrefixLen α.1 ∧
      α.1.colWord.drop (pPrefixLen α.1) =
        u₀ ++ α.1.1 ⟨swapPos α - 1, by have := swapPos_lt α; omega⟩ ::
          α.1.1 ⟨swapPos α, swapPos_lt α⟩ :: v ∧
      (u₀ ++ α.1.1 ⟨swapPos α - 1, by have := swapPos_lt α; omega⟩ :: v).Pairwise (· < ·) ∧
      (∀ z ∈ u₀, z < α.1.1 ⟨swapPos α, swapPos_lt α⟩) ∧
      α.1.1 ⟨swapPos α - 1, by have := swapPos_lt α; omega⟩ < α.1.1 ⟨swapPos α, swapPos_lt α⟩ := by
  set x := pPrefixLen α.1
  have hx : x < n := pPrefixLen_lt_of_not_isPSeq α.2.2
  set t := pOrder α.1.2 ⟨x, hx⟩
  obtain ⟨u, v, hdrop, hpw, hult⟩ := α.2.1 hx
  have hdrop_len : u.length + 1 + v.length = n - x := by
    have := congrArg List.length hdrop; simp at this; omega
  have hpos_eq : swapPos α = x + u.length := by
    have ht_get : α.1.colWord[x + u.length]'(by simp; omega) = t := by
      have h := getElem_eq_of_eq hdrop (i := u.length) (by simp; omega) (by simp)
      simpa [List.getElem_drop, List.getElem_append_right le_rfl] using h
    exact α.1.nodup_colWord.getElem_inj_iff.mp ((colWord_getElem_swapPos α).trans ht_get.symm)
  have hu_ne : u ≠ [] := nonNil_of_qSeq_drop hdrop
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  have hu_split : u = u.dropLast ++ [u.getLast hu_ne] := (List.dropLast_append_getLast hu_ne).symm
  have hlast_eq : u.getLast hu_ne = α.1.1 ⟨swapPos α - 1, by have := swapPos_lt α; omega⟩ := by
    have h := getElem_eq_of_eq hdrop (i := u.length - 1) (by simp; omega) (by simp; omega)
    rw [List.getElem_drop, List.getElem_append_left (by omega), BalancedSeq.getElem_colWord] at h
    rw [List.getLast_eq_getElem hu_ne, ← h]; exact congrArg α.1.1 (Fin.ext (by simp; omega))
  have ht_eq : pOrder α.1.2 ⟨pPrefixLen α.1, hx⟩ = α.1.1 ⟨swapPos α, swapPos_lt α⟩ := by
    have h := colWord_getElem_swapPos α; rw [BalancedSeq.getElem_colWord] at h; exact h.symm
  refine ⟨by omega, u.dropLast, v, by simp; omega, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hdrop, hu_split]
    rw [List.append_assoc, List.singleton_append, hlast_eq, ht_eq]
  · conv at hpw => rw [hu_split]
    rwa [List.append_assoc, List.singleton_append, hlast_eq] at hpw
  · intro z hz; rw [← ht_eq]; exact hult z (List.dropLast_subset u hz)
  · rw [← hlast_eq, ← ht_eq]; exact hult _ (List.getLast_mem hu_ne)

theorem pPrefixLen_lt_swapPos {n : ℕ} (α : QSeqNonP n) : pPrefixLen α.1 < swapPos α :=
  (qSeqNonP_decomp α).1

theorem swapPos_pos {n : ℕ} (α : QSeqNonP n) : 0 < swapPos α :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (pPrefixLen_lt_swapPos α)

/-- Left column index `k` involved in the adjacent swap performed by `psiMap` on `α`. -/
noncomputable def swapColLeft {n : ℕ} (α : QSeqNonP n) : Fin n :=
  α.1.1 ⟨swapPos α - 1, by have := swapPos_lt α; omega⟩
lemma swapColLeft_def {n : ℕ} (α : QSeqNonP n) :
    swapColLeft α = α.1.1 ⟨swapPos α - 1, by have := swapPos_lt α; omega⟩ := by rfl

/-- Right column index `l` involved in the adjacent swap performed by `psiMap` on `α`. -/
noncomputable def swapColRight {n : ℕ} (α : QSeqNonP n) : Fin n :=
  α.1.1 ⟨swapPos α, swapPos_lt α⟩
lemma swapColRight_def {n : ℕ} (α : QSeqNonP n) :
    swapColRight α = α.1.1 ⟨swapPos α, swapPos_lt α⟩ := by rfl

theorem swapColLeft_lt_swapColRight {n : ℕ} (α : QSeqNonP n) : swapColLeft α < swapColRight α :=
  (qSeqNonP_decomp α).2.choose_spec.choose_spec.2.2.2.2

/-- Predicate asserting that `d` is the rightmost descent of a list `l`: `l[d + 1] < l[d]` and
the suffix `l.drop (d + 1)` is strictly increasing. -/
def IsRightmostDescent {α : Type*} [LinearOrder α] (l : List α) (d : ℕ) : Prop :=
  ∃ hd : d + 1 < l.length, l[d + 1]'hd < l[d]'(by omega) ∧ (l.drop (d + 1)).Pairwise (· < ·)

lemma isRightmostDescent_def {α : Type*} [LinearOrder α] (l : List α) (d : ℕ) :
    IsRightmostDescent l d =
      ∃ hd : d + 1 < l.length, l[d + 1]'hd < l[d]'(by omega) ∧
        (l.drop (d + 1)).Pairwise (· < ·) := by rfl

theorem IsRightmostDescent.unique {α : Type*} [LinearOrder α] {l : List α} {d₁ d₂ : ℕ}
    (h₁ : IsRightmostDescent l d₁) (h₂ : IsRightmostDescent l d₂) : d₁ = d₂ := by
  have hnotlt : ∀ {a b : ℕ}, IsRightmostDescent l a → IsRightmostDescent l b → ¬ a < b := by
    intro a b ⟨ha, _, hpwa⟩ ⟨hb, hdescb, _⟩ hab
    have hlt := (List.pairwise_iff_getElem.mp hpwa) (b - (a + 1)) (b + 1 - (a + 1))
      (by simp; omega) (by simp; omega) (by omega)
    simp only [List.getElem_drop, show a + 1 + (b - (a + 1)) = b by omega,
      show a + 1 + (b + 1 - (a + 1)) = b + 1 by omega] at hlt
    exact asymm hlt hdescb
  exact le_antisymm (not_lt.mp (hnotlt h₂ h₁)) (not_lt.mp (hnotlt h₁ h₂))

private theorem exists_isRightmostDescent_of_nodup_not_pairwise {α : Type*} [LinearOrder α] :
    ∀ {l : List α}, l.Nodup → ¬ l.Pairwise (· < ·) → ∃ d, IsRightmostDescent l d
  | [], _, h => absurd List.Pairwise.nil h
  | [_], _, h => absurd (List.pairwise_singleton _ _) h
  | a :: b :: rest, hnd, hnpw => by
    by_cases htail : (b :: rest).Pairwise (· < ·)
    · refine ⟨0, by simp, ?_, by simpa using htail⟩
      have hne : a ≠ b := fun hab ↦ (List.nodup_cons.mp hnd).1 (hab ▸ List.mem_cons_self)
      rcases lt_or_gt_of_ne hne with hab | hba
      · refine absurd (List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, htail⟩) hnpw
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hab
        · exact hab.trans ((List.pairwise_cons.mp htail).1 x hx')
      · exact hba
    · obtain ⟨d, hd, hdesc, hpw⟩ :=
        exists_isRightmostDescent_of_nodup_not_pairwise (List.nodup_cons.mp hnd).2 htail
      exact ⟨d + 1, by simpa using Nat.succ_lt_succ hd, by simpa using hdesc, by simpa using hpw⟩

private theorem exists_isRightmostDescent_of_qSeqNonO {n : ℕ} (β : QSeqNonO n) :
    ∃ d, IsRightmostDescent β.1.colWord d :=
  exists_isRightmostDescent_of_nodup_not_pairwise β.1.nodup_colWord fun hpw ↦ β.2.2 <| by
    rw [isOSeq_iff_rank_eq_zero, BalancedSeq.rank_def, List.wordInvCount_eq_zero_iff]
    exact hpw.imp le_of_lt

/-- The unique rightmost descent index of a non-$o$ $q$-sequence `β : QSeqNonO n`. -/
noncomputable def rightmostDescent {n : ℕ} (β : QSeqNonO n) : ℕ :=
  Classical.choose (exists_isRightmostDescent_of_qSeqNonO β)

theorem isRightmostDescent_rightmostDescent {n : ℕ} (β : QSeqNonO n) :
    IsRightmostDescent β.1.colWord (rightmostDescent β) :=
  Classical.choose_spec (exists_isRightmostDescent_of_qSeqNonO β)

theorem rightmostDescent_eq_of {n : ℕ} (β : QSeqNonO n) {d : ℕ}
    (h : IsRightmostDescent β.1.colWord d) : rightmostDescent β = d :=
  (isRightmostDescent_rightmostDescent β).unique h

private theorem psiFun_props {n : ℕ} (α : QSeqNonP n) :
    let d := swapPos α - 1
    have hd : d + 1 < n := by have := swapPos_pos α; have := swapPos_lt α; omega
    let β : BalancedSeq n := (swapAdjPerm α.1.1 d hd, α.1.2)
    β.rank = α.1.rank + 1 ∧ ¬ IsOSeq β ∧ IsQSeq β ∧ IsRightmostDescent β.colWord d := by
  intro d hd β
  obtain ⟨hpos_gt, u₀, v, hu₀_len, hdrop, hpw, hult, hlt⟩ := qSeqNonP_decomp α
  set x := pPrefixLen α.1
  have hx : x < n := pPrefixLen_lt_of_not_isPSeq α.2.2
  have hxd : x ≤ d := by omega
  have ha_eq : α.1.1 ⟨d, by omega⟩ = α.1.1 ⟨swapPos α - 1, by have := swapPos_lt α; omega⟩ := rfl
  have hb_eq : α.1.1 ⟨d + 1, hd⟩ = α.1.1 ⟨swapPos α, swapPos_lt α⟩ :=
    congrArg α.1.1 (Fin.ext (by simp; omega))
  have hcol_α : α.1.colWord = α.1.colWord.take d ++
      α.1.1 ⟨d, by omega⟩ :: α.1.1 ⟨d + 1, hd⟩ :: α.1.colWord.drop (d + 2) :=
    ofFn_eq_take_cons_cons_drop α.1.1 d hd
  have hcol_β : β.colWord = α.1.colWord.take d ++
      α.1.1 ⟨d + 1, hd⟩ :: α.1.1 ⟨d, by omega⟩ :: α.1.colWord.drop (d + 2) :=
    ofFn_swapAdjPerm α.1.1 d hd
  have happ : (α.1.colWord.take d).drop x ++
      α.1.1 ⟨d, by omega⟩ :: α.1.1 ⟨d + 1, hd⟩ :: α.1.colWord.drop (d + 2) =
      u₀ ++ α.1.1 ⟨d, by omega⟩ :: α.1.1 ⟨d + 1, hd⟩ :: v := by
    have hsplit : α.1.colWord.drop x = (α.1.colWord.take d).drop x ++
        α.1.1 ⟨d, by omega⟩ :: α.1.1 ⟨d + 1, hd⟩ :: α.1.colWord.drop (d + 2) := by
      conv_lhs => rw [hcol_α]; rw [List.drop_append_of_le_length (by simp; omega)]
    have h := hsplit.symm.trans hdrop; rwa [← ha_eq, ← hb_eq] at h
  have hlen_u₀ : ((α.1.colWord.take d).drop x).length = u₀.length := by simp; omega
  have hu₀_eq : (α.1.colWord.take d).drop x = u₀ := (List.append_inj happ hlen_u₀).1
  have hv_eq : α.1.colWord.drop (d + 2) = v := by
    simpa only [List.cons.injEq, true_and] using (List.append_inj happ hlen_u₀).2
  have hrank : β.rank = α.1.rank + 1 := by
    rw [BalancedSeq.rank_def, BalancedSeq.rank_def]
    conv_lhs => rw [hcol_β]
    conv_rhs => rw [hcol_α]
    exact wordInvCount_swap_adj _ _ (by rw [ha_eq, hb_eq]; exact hlt)
  have hnotO : ¬ IsOSeq β := by rw [isOSeq_iff_rank_eq_zero, hrank]; exact Nat.succ_ne_zero _
  have hrmd : IsRightmostDescent β.colWord d := by
    refine ⟨by simp [hd], ?_, ?_⟩
    · simp only [BalancedSeq.getElem_colWord, β, swapAdjPerm, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]; rw [ha_eq, hb_eq]; exact hlt
    · have hdrop_d1 : β.colWord.drop (d + 1) = α.1.1 ⟨d, by omega⟩ :: v := by
        rw [hcol_β, List.drop_append, hv_eq, List.drop_of_length_le (by simp : _ ≤ d + 1),
          List.nil_append, show (α.1.colWord.take d).length = d by simp; omega,
          show d + 1 - d = 1 by omega]; rfl
      rw [hdrop_d1]; exact (List.pairwise_append.mp (by rwa [← ha_eq] at hpw)).2.1
  have hQ : IsQSeq β := by
    have htake_x : β.colWord.take x = (List.ofFn (pOrder α.1.2)).take x := by
      rw [BalancedSeq.colWord_def, take_ofFn_swapAdjPerm_of_le α.1.1 hxd hd,
        ← BalancedSeq.colWord_def]
      exact take_lcpLen_eq α.1.colWord (List.ofFn (pOrder α.1.2))
    by_cases hlt_xd : x < d
    · have hβx_ne : β.colWord[x]'(by simp [hx]) ≠ (List.ofFn (pOrder α.1.2))[x]'(by simp [hx]) := by
        have hβx : β.colWord[x]'(by simp [hx]) = α.1.colWord[x]'(by simp [hx]) := by
          rw [BalancedSeq.getElem_colWord, BalancedSeq.getElem_colWord]
          simpa only [List.getElem_ofFn] using getElem_ofFn_swapAdjPerm_of_lt α.1.1 hlt_xd hd
        rw [hβx]; exact getElem_lcpLen_ne α.1.colWord (List.ofFn (pOrder α.1.2))
          (by rw [← pPrefixLen_def, BalancedSeq.length_colWord]; exact hx)
          (by rw [← pPrefixLen_def, List.length_ofFn]; exact hx)
      have hpfx_β : pPrefixLen β = x :=
        lcpLen_eq_of_take_eq_of_ne _ _ x (by simp [hx]) (by simp [hx]) htake_x hβx_ne
      intro hx'
      have htarget : pOrder β.2 ⟨pPrefixLen β, hx'⟩ = α.1.1 ⟨d + 1, hd⟩ := by
        have hpos_val := colWord_getElem_swapPos α; rw [BalancedSeq.getElem_colWord] at hpos_val
        rw [hb_eq, hpos_val]; exact congrArg (pOrder α.1.2) (Fin.ext hpfx_β)
      refine ⟨u₀, α.1.1 ⟨d, by omega⟩ :: v, ?_, by rwa [← ha_eq] at hpw,
        fun z hz ↦ by rw [htarget, hb_eq]; exact hult z hz⟩
      rw [htarget]; conv_lhs => rw [hpfx_β]
      rw [hcol_β, List.drop_append_of_le_length (by simp; omega), hu₀_eq, hv_eq]
    · have hβx_eq : β.colWord[x]'(by simp [hx]) = (List.ofFn (pOrder α.1.2))[x]'(by simp [hx]) := by
        rw [BalancedSeq.getElem_colWord, List.getElem_ofFn]
        have h1 : β.1 ⟨x, hx⟩ = α.1.1 ⟨d + 1, hd⟩ := by
          have hfin : (⟨x, hx⟩ : Fin n) = ⟨d, by omega⟩ := Fin.ext (by change x = d; omega)
          simp only [β, swapAdjPerm, Equiv.Perm.mul_apply, hfin, Equiv.swap_apply_left]
        have hpos_val := colWord_getElem_swapPos α; rw [BalancedSeq.getElem_colWord] at hpos_val
        rw [h1, hb_eq, hpos_val]
      have hx1_le : x + 1 ≤ pPrefixLen β :=
        le_lcpLen_of_take_eq (by simp; omega) (by simp; omega) (by
          rw [List.take_succ_eq_append_getElem (by simp [hx]),
            List.take_succ_eq_append_getElem (by simp [hx]), htake_x, hβx_eq])
      intro hx'
      have hpw_drop' : (β.colWord.drop (pPrefixLen β)).Pairwise (· < ·) := by
        have hsub : β.colWord.drop (pPrefixLen β) =
            (β.colWord.drop (d + 1)).drop (pPrefixLen β - (x + 1)) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hsub]; exact hrmd.choose_spec.2.drop
      exact split_pairwise_lt hpw_drop' (mem_drop_of_take_eq β hx' (take_lcpLen_eq _ _))
  exact ⟨hrank, hnotO, hQ, hrmd⟩

private noncomputable def psiFun {n : ℕ} (α : QSeqNonP n) : QSeqNonO n :=
  let d := swapPos α - 1
  have hd : d + 1 < n := by have := swapPos_pos α; have := swapPos_lt α; omega
  ⟨(swapAdjPerm α.1.1 d hd, α.1.2), (psiFun_props α).2.2.1, (psiFun_props α).2.1⟩

private theorem psiInv_props {n : ℕ} (β : QSeqNonO n) :
    let d := rightmostDescent β
    have hd : d + 1 < n := by
      simpa only [BalancedSeq.length_colWord] using (isRightmostDescent_rightmostDescent β).choose
    let α : BalancedSeq n := (swapAdjPerm β.1.1 d hd, β.1.2)
    ∃ hα : IsQSeq α ∧ ¬ IsPSeq α, swapPos ⟨α, hα⟩ = d + 1 := by
  intro d hd α
  obtain ⟨_, hdesc, hpw_suf⟩ := isRightmostDescent_rightmostDescent β
  simp only [BalancedSeq.getElem_colWord] at hdesc
  have hcol_β := ofFn_eq_take_cons_cons_drop β.1.1 d hd
  have hcol_α := ofFn_swapAdjPerm β.1.1 d hd
  have htake_d : α.colWord.take d = β.1.colWord.take d := take_ofFn_swapAdjPerm β.1.1 d hd
  set y := pPrefixLen β.1
  by_cases hdy : d < y
  · have hy_le : y ≤ n := pPrefixLen_le β.1
    have hβ_take_y : β.1.colWord.take y = (List.ofFn (pOrder β.1.2)).take y := take_lcpLen_eq _ _
    have hα_take_d : α.colWord.take d = (List.ofFn (pOrder α.2)).take d := by
      rw [htake_d]
      simpa only [List.take_take, min_eq_left hdy.le] using congrArg (List.take d) hβ_take_y
    have hpOrder_d : pOrder α.2 ⟨d, by omega⟩ = β.1.1 ⟨d, by omega⟩ := by
      have h := getElem_eq_of_eq hβ_take_y.symm (i := d) (by simp; omega) (by simp; omega)
      simpa only [List.getElem_take, List.getElem_ofFn, BalancedSeq.getElem_colWord] using h
    have hαd_ne : α.colWord[d]'(by simp; omega) ≠ (List.ofFn (pOrder α.2))[d]'(by simp; omega) := by
      simp only [BalancedSeq.getElem_colWord, List.getElem_ofFn, hpOrder_d, α, swapAdjPerm,
        Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact ne_of_lt hdesc
    have hpfx_α : pPrefixLen α = d :=
      lcpLen_eq_of_take_eq_of_ne _ _ d (by simp; omega) (by simp; omega) hα_take_d hαd_ne
    have hnotP : ¬ IsPSeq α := fun h ↦ by have := (pPrefixLen_eq_n_iff α).mpr h; omega
    have hQ : IsQSeq α := fun hx' ↦ by
      have htarget : pOrder α.2 ⟨pPrefixLen α, hx'⟩ = β.1.1 ⟨d, by omega⟩ :=
        (congrArg (pOrder α.2) (Fin.ext hpfx_α)).trans hpOrder_d
      refine ⟨[β.1.1 ⟨d + 1, hd⟩], β.1.colWord.drop (d + 2), ?_, ?_,
        fun z hz ↦ by rw [htarget]; rcases List.mem_singleton.mp hz with rfl; exact hdesc⟩
      · rw [htarget]; conv_lhs => rw [hpfx_α]
        rw [BalancedSeq.colWord_def, hcol_α, List.drop_append,
          List.drop_of_length_le (by simp : _ ≤ d), List.nil_append,
          show ((List.ofFn β.1.1).take d).length = d by simp; omega, Nat.sub_self, List.drop_zero,
          List.singleton_append]; rfl
      · have hsuf : β.1.colWord.drop (d + 1) = β.1.1 ⟨d + 1, hd⟩ :: β.1.colWord.drop (d + 2) := by
          rw [List.drop_eq_getElem_cons (by simp; omega), BalancedSeq.getElem_colWord]
        simpa only [List.singleton_append, ← hsuf] using hpw_suf
    refine ⟨⟨hQ, hnotP⟩, ?_⟩
    rw [swapPos_def]
    have htarget : pOrder α.2 ⟨pPrefixLen α, pPrefixLen_lt_of_not_isPSeq hnotP⟩ =
        α.1 ⟨d + 1, hd⟩ := by
      rw [show α.1 ⟨d + 1, hd⟩ = β.1.1 ⟨d, by omega⟩ by simp [α, swapAdjPerm], ← hpOrder_d]
      exact congrArg (pOrder α.2) (Fin.ext hpfx_α)
    rw [htarget, Equiv.symm_apply_apply]
  · have hyd : y ≤ d := not_lt.mp hdy; have hy : y < n := by omega
    set t := pOrder β.1.2 ⟨y, hy⟩
    obtain ⟨u', v', hdrop', hpw', hult'⟩ := β.2.1 hy
    have hdrop'_len : u'.length + 1 + v'.length = n - y := by
      have := congrArg List.length hdrop'; simp at this; omega
    have hu'_pos : 0 < u'.length := List.length_pos_of_ne_nil (nonNil_of_qSeq_drop hdrop')
    set m := d - y
    have hm_lt : m + 1 < (u' ++ t :: v').length := by simp; omega
    have hdesc_m : (u' ++ t :: v')[m + 1]'hm_lt < (u' ++ t :: v')[m]'(by omega) := by
      have h1 := getElem_eq_of_eq hdrop' (i := m) (by simp; omega) (by simp; omega)
      have h2 := getElem_eq_of_eq hdrop' (i := m + 1) (by simp; omega) hm_lt
      rw [← h1, ← h2, List.getElem_drop, List.getElem_drop, BalancedSeq.getElem_colWord,
        BalancedSeq.getElem_colWord]
      convert hdesc using 2 <;> exact Fin.ext (by simp; omega)
    have hm_eq : m = u'.length := by
      have hpw_u := (List.pairwise_append.mp hpw').1
      have hpw_v := (List.pairwise_append.mp hpw').2.1
      by_cases h1 : m + 1 < u'.length
      · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)] at hdesc_m
        exact absurd hdesc_m (asymm
          ((List.pairwise_iff_getElem.mp hpw_u) m (m + 1) (by omega) h1 (by omega)))
      · by_cases h2 : m + 1 = u'.length
        · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hdesc_m
          simp only [show m + 1 - u'.length = 0 by omega, List.getElem_cons_zero] at hdesc_m
          exact absurd hdesc_m (asymm (hult' _ (List.getElem_mem (by omega))))
        · by_cases h3 : u'.length < m
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              at hdesc_m
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - u'.length ≠ 0)
            simp only [hk, show m + 1 - u'.length = k + 1 + 1 by omega,
              List.getElem_cons_succ] at hdesc_m
            exact absurd hdesc_m (asymm ((List.pairwise_iff_getElem.mp hpw_v) k (k + 1)
              (by simp at hm_lt; omega) (by simp at hm_lt; omega) (by omega)))
          · omega
    cases hv'_eq : v' with
    | nil => simp only [hv'_eq, List.length_append, List.length_singleton] at hm_lt; omega
    | cons w v'' =>
      subst hv'_eq
      have hβd_eq : β.1.1 ⟨d, by omega⟩ = t := by
        have h := getElem_eq_of_eq hdrop' (i := u'.length) (by simp; omega) (by simp)
        rw [List.getElem_drop, BalancedSeq.getElem_colWord, List.getElem_append_right le_rfl] at h
        simpa [show (⟨pPrefixLen β.1 + u'.length, by omega⟩ : Fin n) = ⟨d, by omega⟩ from
          Fin.ext (by change y + u'.length = d; omega)] using h
      have hβd1_eq : β.1.1 ⟨d + 1, hd⟩ = w := by
        have h := getElem_eq_of_eq hdrop' (i := u'.length + 1) (by simp; omega) (by simp)
        rw [List.getElem_drop, BalancedSeq.getElem_colWord,
          List.getElem_append_right (by omega)] at h
        simpa [show (⟨pPrefixLen β.1 + (u'.length + 1), by omega⟩ : Fin n) = ⟨d + 1, hd⟩ from
          Fin.ext (by change y + (u'.length + 1) = d + 1; omega),
          show u'.length + 1 - u'.length = 1 by omega] using h
      have hwt : w < t := by rwa [hβd_eq, hβd1_eq] at hdesc
      have hα_take_y : α.colWord.take y = (List.ofFn (pOrder α.2)).take y := by
        rw [BalancedSeq.colWord_def, take_ofFn_swapAdjPerm_of_le β.1.1 hyd hd,
          ← BalancedSeq.colWord_def]
        exact take_lcpLen_eq β.1.colWord (List.ofFn (pOrder β.1.2))
      have hαy_ne : α.colWord[y]'(by simp [hy]) ≠ (List.ofFn (pOrder α.2))[y]'(by simp [hy]) := by
        have hαy : α.colWord[y]'(by simp [hy]) = β.1.colWord[y]'(by simp [hy]) := by
          rw [BalancedSeq.getElem_colWord, BalancedSeq.getElem_colWord]
          simpa only [List.getElem_ofFn] using
            getElem_ofFn_swapAdjPerm_of_lt β.1.1 (by omega : y < d) hd
        rw [hαy]; exact getElem_lcpLen_ne β.1.colWord (List.ofFn (pOrder β.1.2))
          (by rw [← pPrefixLen_def, BalancedSeq.length_colWord]; exact hy)
          (by rw [← pPrefixLen_def, List.length_ofFn]; exact hy)
      have hpfx_α : pPrefixLen α = y :=
        lcpLen_eq_of_take_eq_of_ne _ _ y (by simp [hy]) (by simp [hy]) hα_take_y hαy_ne
      have hnotP : ¬ IsPSeq α := fun h ↦ by have := (pPrefixLen_eq_n_iff α).mpr h; omega
      have hdrop_split : β.1.colWord.drop y =
          (β.1.colWord.take d).drop y ++ t :: w :: β.1.colWord.drop (d + 2) := by
        conv_lhs => rw [BalancedSeq.colWord_def, hcol_β, hβd_eq, hβd1_eq]
        rw [List.drop_append_of_le_length (by simp; omega)]; rfl
      have hlen_tdy : ((β.1.colWord.take d).drop y).length = u'.length := by simp; omega
      have hu'_tdy := (List.append_inj (hdrop_split.symm.trans hdrop') hlen_tdy).1
      have hv''_eq : β.1.colWord.drop (d + 2) = v'' := by
        have htail := (List.append_inj (hdrop_split.symm.trans hdrop') hlen_tdy).2
        simp only [List.cons.injEq] at htail; exact htail.2.2
      have hQ : IsQSeq α := fun hx' ↦ by
        have htarget : pOrder α.2 ⟨pPrefixLen α, hx'⟩ = t := congrArg (pOrder α.2) (Fin.ext hpfx_α)
        refine ⟨u' ++ [w], v'', ?_, by simpa only [List.append_assoc, List.singleton_append]
          using hpw', fun z hz ↦ by
            rw [htarget]
            rcases List.mem_append.mp hz with hzu | hzw
            · exact hult' z hzu
            · rcases List.mem_singleton.mp hzw with rfl; exact hwt⟩
        rw [htarget]; conv_lhs => rw [hpfx_α]
        rw [BalancedSeq.colWord_def, hcol_α, List.drop_append_of_le_length (by simp; omega),
          ← BalancedSeq.colWord_def, hu'_tdy, hv''_eq, hβd_eq, hβd1_eq, List.append_assoc,
          List.singleton_append]
      refine ⟨⟨hQ, hnotP⟩, ?_⟩
      rw [swapPos_def]
      have htarget : pOrder α.2 ⟨pPrefixLen α, pPrefixLen_lt_of_not_isPSeq hnotP⟩ =
          α.1 ⟨d + 1, hd⟩ := by
        rw [show α.1 ⟨d + 1, hd⟩ = t by
          simp only [α, swapAdjPerm, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hβd_eq]]
        exact congrArg (pOrder α.2) (Fin.ext hpfx_α)
      rw [htarget, Equiv.symm_apply_apply]

private noncomputable def psiInv {n : ℕ} (β : QSeqNonO n) : QSeqNonP n :=
  let d := rightmostDescent β
  have hd : d + 1 < n := by
    simpa only [BalancedSeq.length_colWord] using (isRightmostDescent_rightmostDescent β).choose
  ⟨(swapAdjPerm β.1.1 d hd, β.1.2), (psiInv_props β).choose⟩

/-- The Konvalinka–Pak rank-raising bijection $\Psi : Q_n \setminus P_n \simeq Q_n \setminus O_n$,
moving the next required canonical $p$-entry one step leftward, with inverse swapping the
rightmost descent of the column word. -/
noncomputable def psiMap (n : ℕ) : QSeqNonP n ≃ QSeqNonO n where
  toFun := psiFun
  invFun := psiInv
  left_inv α := by
    have hrmd : rightmostDescent (psiFun α) = swapPos α - 1 :=
      rightmostDescent_eq_of (psiFun α) (psiFun_props α).2.2.2
    refine Subtype.ext (Prod.ext ?_ rfl)
    change swapAdjPerm (swapAdjPerm α.1.1 (swapPos α - 1) _) (rightmostDescent (psiFun α)) _ = α.1.1
    simp only [hrmd, swapAdjPerm_involutive]
  right_inv β := by
    have hpos : swapPos (psiInv β) = rightmostDescent β + 1 := (psiInv_props β).choose_spec
    refine Subtype.ext (Prod.ext ?_ rfl)
    change swapAdjPerm (swapAdjPerm β.1.1 (rightmostDescent β) _) (swapPos (psiInv β) - 1) _ = β.1.1
    simp only [show swapPos (psiInv β) - 1 = rightmostDescent β by omega, swapAdjPerm_involutive]

theorem psiMap_fst {n : ℕ} (α : QSeqNonP n) :
    (psiMap n α).1.1 = α.1.1 * Equiv.swap ⟨swapPos α - 1, by have := swapPos_lt α; omega⟩
      ⟨swapPos α, swapPos_lt α⟩ := by
  change α.1.1 * Equiv.swap ⟨swapPos α - 1, _⟩ ⟨swapPos α - 1 + 1, _⟩ = _
  have := swapPos_pos α; congr 2; exact Fin.ext (by simp; omega)
theorem psiMap_snd {n : ℕ} (α : QSeqNonP n) : (psiMap n α).1.2 = α.1.2 := by rfl
theorem rank_psiMap {n : ℕ} (α : QSeqNonP n) : (psiMap n α).1.rank = α.1.rank + 1 :=
  (psiFun_props α).1
theorem sign_psiMap {n : ℕ} (α : QSeqNonP n) : (psiMap n α).1.sign = α.1.sign := by rfl

end KonvalinkaPakBijection

/-! ### Fixed-point-free partner involution on `QSeqNonP n` -/

section PartnerInvolution

private theorem partner_pPrefix_eq {n : ℕ} (α : QSeqNonP n) :
    let σ' := α.1.2 * Equiv.swap (swapColLeft α) (swapColRight α)
    (List.ofFn (pOrder σ')).take (pPrefixLen α.1 + 1) =
      (List.ofFn (pOrder α.1.2)).take (pPrefixLen α.1 + 1) ∧
    pPrefixLen (α.1.1, σ') = pPrefixLen α.1 := by
  intro σ'
  set x := pPrefixLen α.1
  have hx : x < n := pPrefixLen_lt_of_not_isPSeq α.2.2
  have hpos_gt : x < swapPos α := pPrefixLen_lt_swapPos α
  have htake_col : α.1.colWord.take x = (List.ofFn (pOrder α.1.2)).take x := take_lcpLen_eq _ _
  have hagree : ∀ a ∈ (permEquivCycleDecomp n α.1.2).1.1.lambdaWord.take x, α.1.2 a = σ' a := by
    intro a ha
    rw [← ofFn_pOrder α.1.2, ← htake_col] at ha
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take, BalancedSeq.length_colWord, lt_inf_iff] at hm
    rw [List.getElem_take, BalancedSeq.getElem_colWord]
    have hne1 : α.1.1 ⟨m, hm.2⟩ ≠ swapColLeft α := fun h ↦ by
      have := congrArg Fin.val (α.1.1.injective h); dsimp at this; omega
    have hne2 : α.1.1 ⟨m, hm.2⟩ ≠ swapColRight α := fun h ↦ by
      have := congrArg Fin.val (α.1.1.injective h); dsimp at this; omega
    simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have htake_succ : (List.ofFn (pOrder σ')).take (x + 1) =
      (List.ofFn (pOrder α.1.2)).take (x + 1) := by
    rw [ofFn_pOrder, ofFn_pOrder]
    exact (take_succ_lambdaWord_permEquivCycleDecomp_eq hx hagree).symm
  refine ⟨htake_succ, ?_⟩
  have htake_x : α.1.colWord.take x = (List.ofFn (pOrder σ')).take x := by
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ x), ← htake_col] using
      (congrArg (List.take x) htake_succ).symm
  have hpx_eq : (List.ofFn (pOrder σ'))[x]'(by simp [hx]) =
      (List.ofFn (pOrder α.1.2))[x]'(by simp [hx]) := by
    have h := getElem_eq_of_eq htake_succ (i := x) (by simp; omega) (by simp; omega)
    simpa only [List.getElem_take] using h
  have hne : α.1.colWord[x]'(by simp [hx]) ≠ (List.ofFn (pOrder σ'))[x]'(by simp [hx]) := by
    rw [hpx_eq]; exact getElem_lcpLen_ne α.1.colWord (List.ofFn (pOrder α.1.2))
      (by rw [← pPrefixLen_def, BalancedSeq.length_colWord]; exact hx)
      (by rw [← pPrefixLen_def, List.length_ofFn]; exact hx)
  exact lcpLen_eq_of_take_eq_of_ne α.1.colWord (List.ofFn (pOrder σ')) x
    (by simp [hx]) (by simp [hx]) htake_x hne

private theorem partner_mem_qSeqNonP {n : ℕ} (α : QSeqNonP n) :
    let σ' := α.1.2 * Equiv.swap (swapColLeft α) (swapColRight α)
    IsQSeq (α.1.1, σ') ∧ ¬ IsPSeq (α.1.1, σ') := by
  intro σ'
  obtain ⟨htake_succ, hpfx⟩ := partner_pPrefix_eq α
  have hx : pPrefixLen α.1 < n := pPrefixLen_lt_of_not_isPSeq α.2.2
  have hpOrder_eq : pOrder σ' ⟨pPrefixLen α.1, hx⟩ = pOrder α.1.2 ⟨pPrefixLen α.1, hx⟩ := by
    have h := getElem_eq_of_eq htake_succ (i := pPrefixLen α.1) (by simp; omega) (by simp; omega)
    simpa only [List.getElem_take, List.getElem_ofFn] using h
  refine ⟨fun hx' ↦ ?_, fun hP ↦ hx.ne (hpfx.symm.trans ((pPrefixLen_eq_n_iff _).mpr hP))⟩
  obtain ⟨u, v, hdrop, hpw, hult⟩ := α.2.1 hx
  have htarget : pOrder σ' ⟨pPrefixLen (α.1.1, σ'), hx'⟩ = pOrder α.1.2 ⟨pPrefixLen α.1, hx⟩ :=
    (congrArg (pOrder σ') (Fin.ext hpfx)).trans hpOrder_eq
  refine ⟨u, v, ?_, hpw, fun z hz ↦ by rw [htarget]; exact hult z hz⟩
  rw [htarget]; conv_lhs => change α.1.colWord.drop (pPrefixLen (α.1.1, σ')); rw [hpfx]
  exact hdrop

/-- Fixed-point-free partner involution on $Q_n \setminus P_n$, interchanging the row endpoints
of the two columns swapped by `psiMap`. -/
noncomputable def partnerInvolution {n : ℕ} (α : QSeqNonP n) : QSeqNonP n :=
  ⟨(α.1.1, α.1.2 * Equiv.swap (swapColLeft α) (swapColRight α)), partner_mem_qSeqNonP α⟩

theorem partnerInvolution_fst {n : ℕ} (α : QSeqNonP n) :
    (partnerInvolution α).1.1 = α.1.1 := by rfl
theorem partnerInvolution_snd {n : ℕ} (α : QSeqNonP n) :
    (partnerInvolution α).1.2 = α.1.2 * Equiv.swap (swapColLeft α) (swapColRight α) := by rfl
theorem pPrefixLen_partnerInvolution {n : ℕ} (α : QSeqNonP n) :
    pPrefixLen (partnerInvolution α).1 = pPrefixLen α.1 := (partner_pPrefix_eq α).2

theorem swapPos_partnerInvolution {n : ℕ} (α : QSeqNonP n) :
    swapPos (partnerInvolution α) = swapPos α := by
  obtain ⟨htake_succ, hpfx⟩ := partner_pPrefix_eq α
  have hx : pPrefixLen α.1 < n := pPrefixLen_lt_of_not_isPSeq α.2.2
  have hpOrder_eq : pOrder (partnerInvolution α).1.2
      ⟨pPrefixLen (partnerInvolution α).1, pPrefixLen_lt_of_not_isPSeq (partnerInvolution α).2.2⟩ =
      pOrder α.1.2 ⟨pPrefixLen α.1, hx⟩ := by
    have heq : pOrder (partnerInvolution α).1.2 ⟨pPrefixLen α.1, hx⟩ =
        pOrder α.1.2 ⟨pPrefixLen α.1, hx⟩ := by
      rw [partnerInvolution_snd]
      have h := getElem_eq_of_eq htake_succ (i := pPrefixLen α.1) (by simp; omega) (by simp; omega)
      simpa only [List.getElem_take, List.getElem_ofFn] using h
    exact (congrArg (pOrder (partnerInvolution α).1.2) (Fin.ext hpfx)).trans heq
  simp only [swapPos_def, partnerInvolution_fst, hpOrder_eq]

theorem swapColLeft_partnerInvolution {n : ℕ} (α : QSeqNonP n) :
    swapColLeft (partnerInvolution α) = swapColLeft α := by
  simp only [swapColLeft_def, partnerInvolution_fst]
  exact congrArg α.1.1 (Fin.ext (by simp [swapPos_partnerInvolution]))
theorem swapColRight_partnerInvolution {n : ℕ} (α : QSeqNonP n) :
    swapColRight (partnerInvolution α) = swapColRight α := by
  simp only [swapColRight_def, partnerInvolution_fst]
  exact congrArg α.1.1 (Fin.ext (by simp [swapPos_partnerInvolution]))
theorem partnerInvolution_involutive {n : ℕ} :
    Function.Involutive (partnerInvolution (n := n)) := fun α ↦ Subtype.ext (Prod.ext rfl <| by
  simp only [partnerInvolution_snd, swapColLeft_partnerInvolution, swapColRight_partnerInvolution,
    mul_assoc, Equiv.swap_mul_self, mul_one])
theorem sign_partnerInvolution {n : ℕ} (α : QSeqNonP n) :
    (partnerInvolution α).1.sign = -α.1.sign := by
  rw [BalancedSeq.sign_def, BalancedSeq.sign_def, partnerInvolution_snd, map_mul,
    Equiv.Perm.sign_swap (ne_of_lt (swapColLeft_lt_swapColRight α))]; simp
theorem rank_partnerInvolution {n : ℕ} (α : QSeqNonP n) :
    (partnerInvolution α).1.rank = α.1.rank := by rfl
theorem psiMap_fst_partnerInvolution {n : ℕ} (α : QSeqNonP n) :
    (psiMap n (partnerInvolution α)).1.1 = (psiMap n α).1.1 := by
  rw [psiMap_fst, psiMap_fst, partnerInvolution_fst]
  congr 2 <;> exact Fin.ext (by simp [swapPos_partnerInvolution])

end PartnerInvolution

/-! ### Pairwise swap identities and characteristic-free cancellation -/

section PairwiseSwapIdentities

private theorem col_row_splits {n : ℕ} (α : QSeqNonP n) :
    let d := swapPos α - 1; let k := swapColLeft α; let l := swapColRight α
    let i := α.1.2 k; let j := α.1.2 l
    let u_c := α.1.colWord.take d; let v_c := α.1.colWord.drop (d + 2)
    let u_r := u_c.map α.1.2; let v_r := v_c.map α.1.2
    u_c.length = u_r.length ∧
    α.1.colWord = u_c ++ k :: l :: v_c ∧ α.1.rowWord = u_r ++ i :: j :: v_r ∧
    (partnerInvolution α).1.colWord = u_c ++ k :: l :: v_c ∧
    (partnerInvolution α).1.rowWord = u_r ++ j :: i :: v_r ∧
    (psiMap n α).1.colWord = u_c ++ l :: k :: v_c ∧
    (psiMap n α).1.rowWord = u_r ++ j :: i :: v_r ∧
    (psiMap n (partnerInvolution α)).1.colWord = u_c ++ l :: k :: v_c ∧
    (psiMap n (partnerInvolution α)).1.rowWord = u_r ++ i :: j :: v_r := by
  intro d k l i j u_c v_c u_r v_r
  have hpos := swapPos_pos α; have hlt := swapPos_lt α
  have hd : d + 1 < n := by omega
  have hk_eq : α.1.1 ⟨d, by omega⟩ = k := rfl
  have hl_eq : α.1.1 ⟨d + 1, hd⟩ = l := congrArg α.1.1 (Fin.ext (by simp; omega))
  have hcol_α : α.1.colWord = u_c ++ k :: l :: v_c := by
    dsimp only [u_c, v_c]; rw [BalancedSeq.colWord_def, ← hk_eq, ← hl_eq]
    exact ofFn_eq_take_cons_cons_drop α.1.1 d hd
  have hcol_ψα : (psiMap n α).1.colWord = u_c ++ l :: k :: v_c := by
    dsimp only [u_c, v_c]
    have hfst : (psiMap n α).1.1 = swapAdjPerm α.1.1 d hd := rfl
    rw [BalancedSeq.colWord_def, hfst, BalancedSeq.colWord_def, ← hk_eq, ← hl_eq]
    exact ofFn_swapAdjPerm α.1.1 d hd
  have hcol_β : (partnerInvolution α).1.colWord = u_c ++ k :: l :: v_c := hcol_α
  have hcol_ψβ : (psiMap n (partnerInvolution α)).1.colWord = u_c ++ l :: k :: v_c := by
    rw [BalancedSeq.colWord_def, psiMap_fst_partnerInvolution, ← BalancedSeq.colWord_def, hcol_ψα]
  have hmap_not : ∀ w : List (Fin n), (∀ c ∈ w, c ≠ swapColLeft α ∧ c ≠ swapColRight α) →
      w.map (partnerInvolution α).1.2 = w.map α.1.2 := fun w hw ↦ List.map_congr_left fun c hc ↦ by
    rw [partnerInvolution_snd, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hw c hc).1 (hw c hc).2]
  have hnot_sub : ∀ {w : List (Fin n)}, w = u_c ∨ w = v_c →
      ∀ c ∈ w, c ≠ swapColLeft α ∧ c ≠ swapColRight α := by
    intro w hw c hc
    have hnd := α.1.nodup_colWord
    rw [hcol_α, List.nodup_append, List.nodup_cons, List.nodup_cons] at hnd
    dsimp only [k, l] at hnd
    rcases hw with rfl | rfl
    · exact ⟨hnd.2.2 c hc _ List.mem_cons_self,
        hnd.2.2 c hc _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
    · exact ⟨fun h ↦ hnd.2.1.1 (List.mem_cons_of_mem _ (h ▸ hc)), fun h ↦ hnd.2.1.2.1 (h ▸ hc)⟩
  have hu_map_β := hmap_not u_c (hnot_sub (Or.inl rfl))
  have hv_map_β := hmap_not v_c (hnot_sub (Or.inr rfl))
  have hβk : (partnerInvolution α).1.2 k = j := by simp [partnerInvolution_snd, k, l, j]
  have hβl : (partnerInvolution α).1.2 l = i := by
    simp [partnerInvolution_snd, k, l, i, Equiv.swap_apply_right]
  refine ⟨by simp [u_r], hcol_α, ?_, hcol_β, ?_, hcol_ψα, ?_, hcol_ψβ, ?_⟩
  · rw [BalancedSeq.rowWord_eq_map_colWord, hcol_α]; simp [u_r, v_r, i, j]
  · rw [BalancedSeq.rowWord_eq_map_colWord, hcol_β]; simp [hu_map_β, hv_map_β, hβk, hβl, u_r, v_r]
  · rw [BalancedSeq.rowWord_eq_map_colWord, psiMap_snd, hcol_ψα]; simp [u_r, v_r, i, j]
  · rw [BalancedSeq.rowWord_eq_map_colWord, psiMap_snd, hcol_ψβ]
    simp [hu_map_β, hv_map_β, hβk, hβl, u_r, v_r]

private theorem zsmul_sub_eq_of_sub_eq {A : Type*} [AddCommGroup A] (s : ℤˣ) {a b c d : A}
    (h : b - a = d - c) :
    (s : ℤ) • a + ((-s : ℤˣ) : ℤ) • b = (s : ℤ) • c + ((-s : ℤˣ) : ℤ) • d := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  · simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg h
  · simpa [sub_eq_add_neg, add_comm] using h

private theorem biparam_pair_swap_eq {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {p q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsBiparamRQMatrix p q M) (hq : NonzeroParam q)
    (α : QSeqNonP n) (hij : α.1.2 (swapColLeft α) < α.1.2 (swapColRight α)) :
    let β := partnerInvolution α; let ψα := psiMap n α; let ψβ := psiMap n β
    (α.1.sign : ℤ) • biparamWordWeight p q M α.1.colWord α.1.rowWord +
      (β.1.sign : ℤ) • biparamWordWeight p q M β.1.colWord β.1.rowWord =
    (ψα.1.sign : ℤ) • biparamWordWeight p q M ψα.1.colWord ψα.1.rowWord +
      (ψβ.1.sign : ℤ) • biparamWordWeight p q M ψβ.1.colWord ψβ.1.rowWord := by
  intro β ψα ψβ
  rw [isBiparamRQMatrix_def] at hM
  obtain ⟨hlen_u, hcol_α, hrow_α, hcol_β, hrow_β, hcol_ψα, hrow_ψα, hcol_ψβ, hrow_ψβ⟩ :=
    col_row_splits α
  set k := swapColLeft α; set l := swapColRight α; set i := α.1.2 k; set j := α.1.2 l
  set u_c := α.1.colWord.take (swapPos α - 1); set v_c := α.1.colWord.drop (swapPos α - 1 + 2)
  set u_r := u_c.map α.1.2; set v_r := v_c.map α.1.2
  have hkl : k < l := swapColLeft_lt_swapColRight α
  have hqij_ne : q ⟨(i, j), hij⟩ ≠ 0 := (nonzeroParam_iff.mp hq) ⟨(i, j), hij⟩
  set P_col := bqInvProd p (u_c ++ k :: l :: v_c); set Q_row := bqInvProd q (u_r ++ i :: j :: v_r)
  have hcol_inv := bqInvProd_swap_adj p u_c v_c hkl
  have hrow_inv := bqInvProd_swap_adj q u_r v_r hij
  set c₀ : 𝕜 := P_col * (q ⟨(i, j), hij⟩ * Q_row)⁻¹
  have hc_α : P_col * Q_row⁻¹ = c₀ * q ⟨(i, j), hij⟩ := by
    simp only [c₀, mul_inv_rev]; rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hqij_ne, mul_one]
  have hc_ψα : (p ⟨(k, l), hkl⟩ * P_col) * (q ⟨(i, j), hij⟩ * Q_row)⁻¹ =
      c₀ * p ⟨(k, l), hkl⟩ := by simp only [c₀]; ring
  have hc_ψβ : (p ⟨(k, l), hkl⟩ * P_col) * Q_row⁻¹ =
      c₀ * (p ⟨(k, l), hkl⟩ * q ⟨(i, j), hij⟩) := by rw [mul_assoc, hc_α]; ring
  set U := biwordProd M u_c u_r; set V := biwordProd M v_c v_r
  have hw_α : biparamWordWeight p q M α.1.colWord α.1.rowWord =
      c₀ • (U * (q ⟨(i, j), hij⟩ • (M k i * M l j)) * V) := by
    rw [biparamWordWeight_def, hcol_α, hrow_α, hc_α, biwordProd_append M hlen_u]
    simp [U, V, mul_assoc, smul_smul]
  have hw_β : biparamWordWeight p q M β.1.colWord β.1.rowWord =
      c₀ • (U * (M k j * M l i) * V) := by
    rw [biparamWordWeight_def, hcol_β, hrow_β, hrow_inv, biwordProd_append M hlen_u]
    simp [c₀, P_col, Q_row, U, V, mul_assoc]
  have hw_ψα : biparamWordWeight p q M ψα.1.colWord ψα.1.rowWord =
      c₀ • (U * (p ⟨(k, l), hkl⟩ • (M l j * M k i)) * V) := by
    rw [biparamWordWeight_def, hcol_ψα, hrow_ψα, hcol_inv, hrow_inv, hc_ψα,
      biwordProd_append M hlen_u]; simp [U, V, mul_assoc, smul_smul]
  have hw_ψβ : biparamWordWeight p q M ψβ.1.colWord ψβ.1.rowWord =
      c₀ • (U * ((p ⟨(k, l), hkl⟩ * q ⟨(i, j), hij⟩) • (M l i * M k j)) * V) := by
    rw [biparamWordWeight_def, hcol_ψβ, hrow_ψβ, hcol_inv, hc_ψβ, biwordProd_append M hlen_u]
    simp [U, V, mul_assoc, smul_smul]
  rw [sign_psiMap, sign_psiMap, sign_partnerInvolution]
  refine zsmul_sub_eq_of_sub_eq α.1.sign ?_
  rw [hw_α, hw_β, hw_ψα, hw_ψβ, ← smul_sub, ← smul_sub]
  congr 1; rw [← sub_mul, ← mul_sub, hM.2 k l i j hij hkl, mul_sub, sub_mul]

private theorem rq_pair_swap_eq {A : Type*} [Ring A] {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) (α : QSeqNonP n)
    (hij : α.1.2 (swapColLeft α) < α.1.2 (swapColRight α)) :
    let β := partnerInvolution α; let ψα := psiMap n α; let ψβ := psiMap n β
    (α.1.sign : ℤ) • biwordProd M α.1.colWord α.1.rowWord +
      (β.1.sign : ℤ) • biwordProd M β.1.colWord β.1.rowWord =
    (ψα.1.sign : ℤ) • biwordProd M ψα.1.colWord ψα.1.rowWord +
      (ψβ.1.sign : ℤ) • biwordProd M ψβ.1.colWord ψβ.1.rowWord := by
  intro β ψα ψβ
  rw [isRQMatrix_def] at hM
  obtain ⟨hlen_u, hcol_α, hrow_α, hcol_β, hrow_β, hcol_ψα, hrow_ψα, hcol_ψβ, hrow_ψβ⟩ :=
    col_row_splits α
  have hcr' := congrArg Neg.neg (hM.2 (swapColLeft α) (swapColRight α)
    (α.1.2 (swapColLeft α)) (α.1.2 (swapColRight α)) hij (swapColLeft_lt_swapColRight α))
  simp only [neg_sub] at hcr'
  rw [sign_psiMap, sign_psiMap, sign_partnerInvolution]
  refine zsmul_sub_eq_of_sub_eq α.1.sign ?_
  rw [hcol_α, hrow_α, hcol_β, hrow_β, hcol_ψα, hrow_ψα, hcol_ψβ, hrow_ψβ,
    biwordProd_append M hlen_u, biwordProd_append M hlen_u,
    biwordProd_append M hlen_u, biwordProd_append M hlen_u]
  simp only [biwordProd_cons]
  rw [← mul_sub, ← mul_assoc, ← mul_assoc, ← sub_mul, hcr', sub_mul, mul_assoc, mul_assoc, mul_sub]

private theorem arq_pair_swap_eq {A : Type*} [Ring A] {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsARQMatrix M) (α : QSeqNonP n)
    (hij : α.1.2 (swapColLeft α) < α.1.2 (swapColRight α)) :
    let β := partnerInvolution α; let ψα := psiMap n α; let ψβ := psiMap n β
    biwordProd M α.1.colWord α.1.rowWord + biwordProd M β.1.colWord β.1.rowWord =
    biwordProd M ψα.1.colWord ψα.1.rowWord + biwordProd M ψβ.1.colWord ψβ.1.rowWord := by
  intro β ψα ψβ
  rw [isARQMatrix_def] at hM
  obtain ⟨hlen_u, hcol_α, hrow_α, hcol_β, hrow_β, hcol_ψα, hrow_ψα, hcol_ψβ, hrow_ψβ⟩ :=
    col_row_splits α
  have hcross := hM.2 (swapColLeft α) (swapColRight α)
    (α.1.2 (swapColLeft α)) (α.1.2 (swapColRight α)) hij (swapColLeft_lt_swapColRight α)
  rw [hcol_α, hrow_α, hcol_β, hrow_β, hcol_ψα, hrow_ψα, hcol_ψβ, hrow_ψβ,
    biwordProd_append M hlen_u, biwordProd_append M hlen_u,
    biwordProd_append M hlen_u, biwordProd_append M hlen_u]
  simp only [biwordProd_cons]
  rw [← mul_add, ← mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← add_mul,
    ← add_mul, add_comm (M (swapColLeft α) _ * _), hcross, add_comm (M (swapColRight α) _ * _)]

private theorem sum_oSeq_eq_sum_pSeq_of_pair_eq {A : Type*} [AddCommGroup A] {n : ℕ}
    (f : BalancedSeq n → A)
    (hpair : ∀ α : QSeqNonP n, α.1.2 (swapColLeft α) < α.1.2 (swapColRight α) →
      f α.1 + f (partnerInvolution α).1 =
        f (psiMap n α).1 + f (psiMap n (partnerInvolution α)).1) :
    (∑ α : OSeq n, f α.1) = ∑ α : PSeq n, f α.1 := by
  have hnon : (∑ α : QSeqNonP n, f α.1) = ∑ β : QSeqNonO n, f β.1 := by
    classical
    rw [← (psiMap n).sum_comp]
    set P : QSeqNonP n → Prop := fun α ↦ α.1.2 (swapColLeft α) < α.1.2 (swapColRight α)
    have hsplit := fun g : QSeqNonP n → A ↦
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (QSeqNonP n)) P g).symm
    rw [hsplit (fun α ↦ f α.1), hsplit (fun α ↦ f (psiMap n α).1)]
    have hbij : ∀ g : QSeqNonP n → A,
        (∑ α ∈ Finset.univ.filter (fun α ↦ ¬ P α), g α) =
          ∑ α ∈ Finset.univ.filter P, g (partnerInvolution α) := fun g ↦
      Finset.sum_bij (fun α _ ↦ partnerInvolution α)
        (fun α hα ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, partnerInvolution_snd,
            swapColLeft_partnerInvolution, swapColRight_partnerInvolution, Equiv.Perm.mul_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right] at hα ⊢
          exact lt_of_le_of_ne (not_lt.mp hα)
            (α.1.2.injective.ne (ne_of_lt (swapColLeft_lt_swapColRight α))).symm)
        (fun _ _ _ _ h ↦ partnerInvolution_involutive.injective h)
        (fun α hα ↦ ⟨partnerInvolution α, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, partnerInvolution_snd,
            swapColLeft_partnerInvolution, swapColRight_partnerInvolution, Equiv.Perm.mul_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_right] at hα ⊢
          exact not_lt.mpr hα.le, partnerInvolution_involutive α⟩)
        (fun α _ ↦ congrArg g (partnerInvolution_involutive α).symm)
    rw [hbij (fun α ↦ f α.1), hbij (fun α ↦ f (psiMap n α).1),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α hα ↦ hpair α (Finset.mem_filter.mp hα).2
  have hQ_sub : ∀ (P : BalancedSeq n → Prop) [DecidablePred P], (∀ α, P α → IsQSeq α) →
      (∑ q : QSeq n, f q.1) =
        (∑ α : {α : BalancedSeq n // P α}, f α.1) +
        (∑ β : {α : BalancedSeq n // IsQSeq α ∧ ¬ P α}, f β.1) := fun P _ hPQ ↦ by
    have hQ : (∑ q : QSeq n, f q.1) = ∑ α ∈ Finset.univ.filter IsQSeq, f α :=
      (Finset.sum_subtype (Finset.univ.filter IsQSeq) (fun _ ↦ by simp) f).symm
    rw [hQ, ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter IsQSeq) P f]
    congr 1
    · have hf1 : (Finset.univ.filter IsQSeq).filter P = Finset.univ.filter P := by
        ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPQ α h, h⟩⟩
      rw [hf1]; exact Finset.sum_subtype _ (fun _ ↦ by simp) f
    · have hf2 : (Finset.univ.filter IsQSeq).filter (fun α ↦ ¬ P α) =
          Finset.univ.filter (fun α ↦ IsQSeq α ∧ ¬ P α) := by ext α; simp [Finset.mem_filter]
      rw [hf2]; exact Finset.sum_subtype _ (fun _ ↦ by simp) f
  have hO := hQ_sub IsOSeq fun _ h ↦ h.isQSeq
  have hP := hQ_sub IsPSeq fun _ h ↦ h.isQSeq
  exact add_right_cancel ((hO.symm.trans hP).trans (congrArg _ hnon))

end PairwiseSwapIdentities

/-! ### Main Cayley–Moore determinantal and permanental equalities -/

section CayleyMooreMainTheorems

private theorem oSeq_colWord_rowWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((oSeqEquivPerm n).symm σ).1.colWord = List.finRange n ∧
    ((oSeqEquivPerm n).symm σ).1.rowWord = List.ofFn σ :=
  ⟨(isOSeq_iff_colWord _).mp ((oSeqEquivPerm n).symm σ).2, by rw [BalancedSeq.rowWord_def]; rfl⟩

private theorem pSeq_colWord_rowWord {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((pSeqEquivPerm n).symm σ).1.colWord = (permEquivCycleDecomp n σ).1.1.lambdaWord ∧
    ((pSeqEquivPerm n).symm σ).1.rowWord = (permEquivCycleDecomp n σ).1.1.muWord := by
  have hcol : ((pSeqEquivPerm n).symm σ).1.colWord = (permEquivCycleDecomp n σ).1.1.lambdaWord :=
    (isPSeq_iff_colWord _).mp ((pSeqEquivPerm n).symm σ).2
  refine ⟨hcol, ?_⟩
  rw [BalancedSeq.rowWord_eq_map_colWord, hcol]
  exact (muWord_permEquivCycleDecomp σ).symm

private theorem biwordProd_finRange_ofFn {A : Type*} [Semiring A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (σ : Equiv.Perm (Fin n)) :
    biwordProd M (List.finRange n) (List.ofFn σ) =
      ((List.finRange n).map fun i ↦ M i (σ i)).prod := by
  have hzip : ∀ l : List (Fin n), l.zip (l.map σ) = l.map fun c ↦ (c, σ c) := fun l ↦ by
    induction l with | nil => rfl | cons a l ih => simp [ih]
  simp only [biwordProd_def, matrixWordProd_def, List.ofFn_eq_map, hzip, List.map_map]; rfl

/-- Biparameter Cayley–Moore determinantal equality: for any
$(\mathbf{p}, \mathbf{q})$-right-quantum matrix `M` over a `𝕜`-algebra `A` with everywhere-nonzero
row parameter `q`, $\mathrm{Mdet}_{\mathbf{p},\mathbf{q}}(M) = \mathrm{Cdet}_{\mathbf{q}}(M)$
(independently of the column parameter `p`). -/
theorem mdetBiparam_eq_cdetQ_of_isBiparamRQMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} {p q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsBiparamRQMatrix p q M) (hq : NonzeroParam q) :
    mdetBiparam p q M = cdetQ q M := by
  set f : BalancedSeq n → A :=
    fun α ↦ (α.sign : ℤ) • biparamWordWeight p q M α.colWord α.rowWord
  have hOP := sum_oSeq_eq_sum_pSeq_of_pair_eq f (biparam_pair_swap_eq hM hq)
  rw [← (oSeqEquivPerm n).symm.sum_comp, ← (pSeqEquivPerm n).symm.sum_comp] at hOP
  rw [mdetBiparam_eq_sum_perm, cdetQ_eq_sum_bqWordWeight]
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).symm.trans
    (hOP.symm.trans (Finset.sum_congr rfl fun σ _ ↦ ?_))
  · obtain ⟨hc, hr⟩ := pSeq_colWord_rowWord σ
    simp only [f, hc, hr, BalancedSeq.sign_def, clowSeqBiparamWeight_def]; rfl
  · obtain ⟨hc, hr⟩ := oSeq_colWord_rowWord σ
    simp only [f, hc, hr, BalancedSeq.sign_def, biparamWordWeight_def, bqWordWeight_def,
      bqInvProd_finRange, one_mul]; rfl

/-- Symmetric form of `mdetBiparam_eq_cdetQ_of_isBiparamRQMatrix`:
$\mathrm{Cdet}_{\mathbf{q}}(M) = \mathrm{Mdet}_{\mathbf{p},\mathbf{q}}(M)$. -/
theorem cdetQ_eq_mdetBiparam_of_isBiparamRQMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A]
    {n : ℕ} {p q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsBiparamRQMatrix p q M) (hq : NonzeroParam q) :
    cdetQ q M = mdetBiparam p q M :=
  (mdetBiparam_eq_cdetQ_of_isBiparamRQMatrix hM hq).symm

/-- Multiparameter $\mathbf{q}$-right-quantum Cayley–Moore determinantal equality: for any
multiparameter $\mathbf{q}$-right-quantum matrix `M` over a `𝕜`-algebra `A` with everywhere-nonzero
`q`, $\mathrm{Cdet}_{\mathbf{q}}(M) = \mathrm{Mdet}_{\mathbf{q}}(M)$. -/
theorem cdetQ_eq_mdetQ_of_isQRQMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {n : ℕ}
    {q : StrictPair n → 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsQRQMatrix q M) (hq : NonzeroParam q) :
    cdetQ q M = mdetQ q M := by
  rw [← mdetBiparam_self]
  exact cdetQ_eq_mdetBiparam_of_isBiparamRQMatrix ((isBiparamRQMatrix_self_iff q M).mpr hM) hq

/-- Multiparameter $\mathbf{q}$-right-quantum Cayley–Moore determinantal equality in the universal
$\mathbf{q}$-right-quantum algebra `QRQAlgebra 𝕜 n q`. -/
theorem cdetQ_eq_mdetQ_qrqGenMatrix {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {q : StrictPair n → 𝕜} (hq : NonzeroParam q) :
    cdetQ q (qrqGenMatrix 𝕜 n q) = mdetQ q (qrqGenMatrix 𝕜 n q) :=
  cdetQ_eq_mdetQ_of_isQRQMatrix (isQRQMatrix_qrqGenMatrix 𝕜 n q) hq

/-- Single-parameter $q$-right-quantum Cayley–Moore determinantal equality: for `q ≠ 0` and any
$q$-RQ matrix `M`, $\mathrm{Cdet}_q(M) = \mathrm{Mdet}_q(M)$. -/
theorem cdetSingle_eq_mdetSingle_of_isSingleQRQMatrix {𝕜 A : Type*} [Field 𝕜] [Ring A]
    [Algebra 𝕜 A] {n : ℕ} {q : 𝕜} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsSingleQRQMatrix q M) (hq : q ≠ 0) :
    cdetSingle q M = mdetSingle q M := by
  rw [← cdetQ_constParam, ← mdetQ_constParam]
  exact cdetQ_eq_mdetQ_of_isQRQMatrix ((isQRQMatrix_constParam_iff q M).mpr hM)
    (nonzeroParam_constParam n hq)

/-- Cayley–Moore determinantal equality for right-quantum (RQ) matrices over an arbitrary ring `A`:
$\mathrm{Cdet}(M) = \mathrm{Mdet}(M)$. -/
theorem cdet_eq_mdet_of_isRQMatrix {A : Type*} [Ring A] {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsRQMatrix M) :
    cdet M = mdet M := by
  set f : BalancedSeq n → A := fun α ↦ (α.sign : ℤ) • biwordProd M α.colWord α.rowWord
  have hOP := sum_oSeq_eq_sum_pSeq_of_pair_eq f (rq_pair_swap_eq hM)
  rw [← (oSeqEquivPerm n).symm.sum_comp, ← (pSeqEquivPerm n).symm.sum_comp] at hOP
  rw [cdet_def, mdet_eq_sum_perm]
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).symm.trans
    (hOP.trans (Finset.sum_congr rfl fun σ _ ↦ ?_))
  · obtain ⟨hc, hr⟩ := oSeq_colWord_rowWord σ
    simp only [f, hc, hr, BalancedSeq.sign_def, biwordProd_finRange_ofFn]; rfl
  · obtain ⟨hc, hr⟩ := pSeq_colWord_rowWord σ
    simp only [f, hc, hr, BalancedSeq.sign_def, clowSeqWeight_eq_biwordProd]; rfl

/-- Cayley–Moore determinantal equality in the universal right-quantum algebra `RQAlgebra 𝕜 n` over
any commutative ring `𝕜`. -/
theorem cdet_eq_mdet_rqGenMatrix {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    cdet (rqGenMatrix 𝕜 n) = mdet (rqGenMatrix 𝕜 n) :=
  cdet_eq_mdet_of_isRQMatrix (isRQMatrix_rqGenMatrix 𝕜 n)

/-- Cayley–Moore permanental equality for antisymmetric right-quantum (ARQ) matrices over an
arbitrary ring `A`: $\mathrm{Cper}(M) = \mathrm{Mper}(M)$. -/
theorem cper_eq_mper_of_isARQMatrix {A : Type*} [Ring A] {n : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : IsARQMatrix M) :
    cper M = mper M := by
  set f : BalancedSeq n → A := fun α ↦ biwordProd M α.colWord α.rowWord
  have hOP := sum_oSeq_eq_sum_pSeq_of_pair_eq f (arq_pair_swap_eq hM)
  rw [← (oSeqEquivPerm n).symm.sum_comp, ← (pSeqEquivPerm n).symm.sum_comp] at hOP
  rw [cper_def, mper_def, ← (permEquivCycleDecomp n).sum_comp]
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).symm.trans
    (hOP.trans (Finset.sum_congr rfl fun σ _ ↦ ?_))
  · obtain ⟨hc, hr⟩ := oSeq_colWord_rowWord σ
    simp only [f, hc, hr, biwordProd_finRange_ofFn]
  · obtain ⟨hc, hr⟩ := pSeq_colWord_rowWord σ
    simp only [f, hc, hr, clowSeqWeight_eq_biwordProd]

/-- Cayley–Moore permanental equality in the universal antisymmetric right-quantum algebra
`ARQAlgebra 𝕜 n` over any commutative ring `𝕜`. -/
theorem cper_eq_mper_arqGenMatrix {𝕜 : Type*} [CommRing 𝕜] {n : ℕ} :
    cper (arqGenMatrix 𝕜 n) = mper (arqGenMatrix 𝕜 n) :=
  cper_eq_mper_of_isARQMatrix (isARQMatrix_arqGenMatrix 𝕜 n)

end CayleyMooreMainTheorems

end Papers.arxiv_2607_13186
