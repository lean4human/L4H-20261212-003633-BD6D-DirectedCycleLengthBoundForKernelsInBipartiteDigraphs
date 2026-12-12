import Target

-- The two directed hexagons occupy vertices 0–5 and 6–11.
-- Vertices 12 and 13 form the tail starting at vertex 6.
private def arc (u v : Fin 14) : Prop :=
  (u, v) ∈ ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
    (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 6),
    (1, 6), (3, 6), (5, 6), (6, 12), (12, 13)] : List (Fin 14 × Fin 14))

private instance (u v : Fin 14) : Decidable (arc u v) :=
  inferInstanceAs (Decidable (_ ∈ _))

private def color (u : Fin 14) : Bool :=
  if u = 12 then true else if u = 13 then false else u.val % 2 == 1

private def block (u : Fin 14) : ℕ :=
  if u.val < 12 then u.val / 6 else u.val - 10

private def phase (u : Fin 14) : ℕ := u.val % 6

private theorem arc_loopless : ∀ v, ¬ arc v v := by decide

private theorem arc_source_free : ∀ v, ∃ u, arc u v := by decide

private theorem arc_bipartite : ∀ u v, arc u v → color u ≠ color v := by decide

private theorem arc_block : ∀ u v, arc u v → block u ≤ block v := by decide

private theorem arc_phase :
    ∀ u v, arc u v → block u = block v → phase v = (phase u + 1) % 6 := by decide

private theorem cycle_length_mod_six {len : ℕ} (hlen : 2 ≤ len) (c : Fin len → Fin 14)
    (h : ∀ i : Fin len,
      arc (c i) (c ⟨(i.val + 1) % len, Nat.mod_lt _ (by omega)⟩)) :
    len % 6 = 0 := by
  let first : Fin len := ⟨0, by omega⟩
  let last : Fin len := ⟨len - 1, by omega⟩
  have step (i : ℕ) (hi : i + 1 < len) :
      arc (c ⟨i, by omega⟩) (c ⟨i + 1, hi⟩) := by
    simpa [Nat.mod_eq_of_lt hi] using h ⟨i, by omega⟩
  have wrap : arc (c last) (c first) := by
    have hs : len - 1 + 1 = len := by omega
    simpa [last, first, hs] using h last
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j < len) :
      block (c ⟨i, by omega⟩) ≤ block (c ⟨j, hj⟩) := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      exact (ih (by omega)).trans (arc_block _ _ (step j hj))
  have same (i : ℕ) (hi : i < len) : block (c ⟨i, hi⟩) = block (c first) :=
    le_antisymm
      ((mono i (len - 1) (by omega) (by omega)).trans (arc_block _ _ wrap))
      (mono 0 i (Nat.zero_le i) hi)
  have phases (i : ℕ) (hi : i < len) :
      phase (c ⟨i, hi⟩) = (phase (c first) + i) % 6 := by
    induction i with
    | zero => simp [first, phase]
    | succ i ih =>
      have hi' : i < len := by omega
      rw [arc_phase _ _ (step i hi) ((same i hi').trans (same (i + 1) hi).symm), ih hi']
      omega
  have loop : phase (c first) = (phase (c last) + 1) % 6 :=
    arc_phase _ _ wrap (same (len - 1) (by omega))
  rw [show phase (c last) = (phase (c first) + (len - 1)) % 6 from
    phases (len - 1) (by omega)] at loop
  omega

private def near (u v : Fin 14) : Prop :=
  u = v ∨ arc u v ∨ ∃ w, arc u w ∧ arc w v

private instance (u v : Fin 14) : Decidable (near u v) := by
  unfold near
  infer_instance

private theorem path_near {u v : Fin 14} {k : ℕ} (hk : k ≤ 2)
    (p : Fin (k + 1) → Fin 14) (hu : p ⟨0, Nat.succ_pos k⟩ = u)
    (hv : p (Fin.last k) = v) (ha : ∀ i : Fin k, arc (p i.castSucc) (p i.succ)) :
    near u v := by
  interval_cases k
  · left
    rw [← hu, ← hv]
    rfl
  · right
    left
    rw [← hu, ← hv]
    exact ha 0
  · right
    right
    rw [← hu, ← hv]
    exact ⟨p 1, ha 0, ha 1⟩

private def withoutEntry (i : Fin 5) : Fin 14 :=
  (![0, 3, 8, 11, 13] : Fin 5 → Fin 14) i

private def withEntry (i : Fin 5) : Fin 14 :=
  (![1, 3, 5, 9, 6] : Fin 5 → Fin 14) i

private def beforeWithoutEntry (i : Fin 5) (u : Fin 14) : Prop :=
  near u (withoutEntry i) ∧ u ≠ 6

private def beforeWithEntry (i : Fin 5) (u : Fin 14) : Prop :=
  if i = 4 then u = 6 else near u (withEntry i) ∧ ¬ arc u 6

private instance (i : Fin 5) (u : Fin 14) : Decidable (beforeWithoutEntry i u) := by
  unfold beforeWithoutEntry
  infer_instance

private instance (i : Fin 5) (u : Fin 14) : Decidable (beforeWithEntry i u) := by
  unfold beforeWithEntry
  infer_instance

private theorem without_disjoint (i j : Fin 5) (u : Fin 14) :
    beforeWithoutEntry i u → beforeWithoutEntry j u → i = j := by
  revert u
  fin_cases i <;> fin_cases j <;> decide

private theorem with_disjoint (i j : Fin 5) (u : Fin 14) :
    beforeWithEntry i u → beforeWithEntry j u → i = j := by
  revert u
  fin_cases i <;> fin_cases j <;> decide

private theorem demand_bound (Q : Finset (Fin 14))
    (P : Fin 5 → Fin 14 → Prop)
    (hchoose : ∀ i, ∃ u ∈ Q, P i u)
    (hdisjoint : ∀ i j u, P i u → P j u → i = j) :
    5 ≤ Q.card := by
  classical
  choose u hu hp using hchoose
  let pick (i : Fin 5) : Q := ⟨u i, hu i⟩
  have hinj : Function.Injective pick := by
    intro i j hij
    have hv : u i = u j := congrArg Subtype.val hij
    exact hdisjoint i j (u i) (hp i) (hv ▸ hp j)
  simpa using Fintype.card_le_of_injective pick hinj

private theorem cover_bound (Q : Finset (Fin 14))
    (hind : ∀ u ∈ Q, ∀ v ∈ Q, ¬ arc u v)
    (hcover : ∀ v, ∃ u ∈ Q, near u v) :
    5 ≤ Q.card := by
  by_cases hentry : (6 : Fin 14) ∈ Q
  · apply demand_bound Q beforeWithEntry _ with_disjoint
    intro i
    by_cases hi : i = 4
    · exact ⟨6, hentry, by simp [beforeWithEntry, hi]⟩
    · obtain ⟨u, hu, hnear⟩ := hcover (withEntry i)
      exact ⟨u, hu, by simpa [beforeWithEntry, hi] using And.intro hnear (hind u hu 6 hentry)⟩
  · apply demand_bound Q beforeWithoutEntry _ without_disjoint
    intro i
    obtain ⟨u, hu, hnear⟩ := hcover (withoutEntry i)
    exact ⟨u, hu, hnear, fun heq => hentry (heq ▸ hu)⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  obtain ⟨len, ⟨hlen, c, _, hc⟩, _, Q, hind, hcover, hcap⟩ :=
    claim 2 14 (by decide) (by decide) arc arc_loopless arc_source_free ⟨color, arc_bipartite⟩
  have hmod := cycle_length_mod_six hlen c hc
  have hbound : 5 ≤ Q.card := cover_bound Q hind fun v => by
    obtain ⟨u, hu, k, hk, p, _, hstart, hfinish, harcs⟩ := hcover v
    exact ⟨u, hu, path_near hk p hstart hfinish harcs⟩
  have hpositive : 0 < len := by omega
  have hlo : 5 * len ≤ Q.card * len := Nat.mul_le_mul_right len hbound
  change Q.card * len ≤ (len + 2) / 3 * 14 at hcap
  omega
