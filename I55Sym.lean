module

public import I55Lift
@[expose] public section

/-! # The symmetry group of the residues, and the induction on layers -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace I55

variable {n : ℕ} [NeZero n] {w : ZMod n → Letter}
variable {c : ℤ → ℤ → ZMod 2} {F : State n → Prop} {t m : ℤ}

theorem tri_finite (t m : ℤ) : {e | Tri t m e}.Finite := by
  refine (Finset.Icc (0:ℤ) m ×ˢ Finset.Icc (0:ℤ) m ×ˢ (Finset.univ : Finset Bool)).finite_toSet.subset ?_
  rintro ⟨x, y, b⟩ h
  simp only [Tri, Set.mem_ofPred_eq] at h
  simp; omega

/-- The heading does not matter for the charge equation. -/
theorem Bal.turn {s : State n} (h : Bal w c s) (d : Dir) : Bal w c ⟨s.phase, s.pos, d⟩ := h

theorem Bal.same {s s' : State n} (h : Bal w c s) (p : s'.pos = s.pos)
    (b : ∀ e, mk w (s'.phase e) = mk w (s.phase e)) : Bal w c s' :=
  h.flip p (fun _ _ => 0) (fun _ _ => by simp [b]) (fun _ _ => by simp [b])

/-- Move the vertex across an edge, changing only the phase on that edge. -/
theorem hop (g : Good w) {s : State n} (h : Bal w c s) (d d' : Dir) : ∃ s', Bal w c s' ∧
    s'.pos = go s.pos d ∧ s'.dir = d' ∧ ∀ e, e ≠ edge s.pos d → s'.phase e = s.phase e := by
  obtain ⟨q, _, q2⟩ := exists_L g (mk w (s.phase (edge s.pos d)) + 1)
  exact ⟨⟨Function.update s.phase (edge s.pos d) q, go s.pos d, d'⟩,
    h.move g d (Or.inr ⟨rfl, by simp [q2]⟩) (fun e he => by simp [he]), rfl, rfl,
    fun e he => by simp [he]⟩

/-- The inner phases of any state at a vertex not closed in the inner window occur next to a free
edge. -/
theorem exists_bd (g : Good w) {s : State n} (h : Bal w c s) (d : Dir)
    (o : ¬ Tri (t+1) m (edge s.pos d)) : ∃ σ, Bal w c σ ∧ Bd t m σ.pos σ.dir ∧
      ∀ e, Tri (t+1) m e → σ.phase e = s.phase e := by
  by_cases f : Tri t m (edge s.pos d)
  · rcases hp : s.pos with ⟨x, y⟩
    by_cases u : x + y = t
    · exact ⟨_, h.turn .N, Or.inl (by simp only [hp, edge, Tri]; omega), fun _ _ => rfl⟩
    · obtain ⟨σ, h1, h2, h3, h4⟩ := hop g h d .E
      refine ⟨σ, h1, Or.inr ?_, fun e he => h4 e (fun h => o (h ▸ he))⟩
      rw [h2, h3]; rw [hp] at o f ⊢
      cases d <;> simp only [Tri, edge, go, Dir.ccw] at * <;> omega
  · exact ⟨_, h.turn d, Or.inl f, fun _ _ => rfl⟩

theorem even_of_cast (g : Good w) (a : ZMod (count w .L n))
    (h : ZMod.castHom (even_iff_two_dvd.mp g.L_even) (ZMod 2) a = 0) : ∃ x, a = x + x := by
  have : NeZero (count w .L n) := ⟨g.L_pos.ne'⟩
  have e : ((a.val : ℕ) : ZMod (count w .L n)) = a := ZMod.natCast_zmod_val a
  rw [← e, map_natCast, ZMod.natCast_eq_zero_iff_even] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨(k : ℕ), by rw [← e, hk]; push_cast; rfl⟩

/-- Two states with the same inner phases have residues that differ by an allowed shift. -/
theorem diff_adm (g : Good w) (tm : t + 1 < m) {s s' : State n} (h : Bal w c s) (h' : Bal w c s')
    (b : Bd t m s.pos s.dir) (b' : Bd t m s'.pos s'.dir)
    (a : ∀ e, Tri (t+1) m e → s'.phase e = s.phase e) : res w t s' - res w t s ∈ Adm w t := by
  refine ⟨fun i hi => ?_, fun j hj => ?_, fun j => ?_⟩
  · simp [(res_supp t s).1 i hi, (res_supp t s').1 i hi]
  · simp [(res_supp t s).2 j hj, (res_supp t s').2 j hj]
  by_cases hj : 1 ≤ j ∧ j ≤ t
  · apply even_of_cast g
    have B0 : ∀ s : State n, Bal w c s → Bd t m s.pos s.dir →
        mk w (sh t s (2*j)) + mk w (s.phase (j, t+1-j, false)) + mk w (s.phase (j, t+1-j, true)) +
          mk w (sh t s (2*j-1)) = c j (t+1-j) := by
      intro s h b
      have := h j (t+1-j)
      have np : s.pos ≠ (j, t+1-j) := by
        intro hp; rw [hp] at b
        cases hd : s.dir <;> simp only [hd, Bd, Tri, edge, Dir.ccw] at b <;> omega
      rw [ite_eq_right np, add_zero, show t+1-j-1 = t-j by ring] at this
      rw [sh, sh, sE_even, show 2*j-1 = 2*(j-1)+1 by ring, sE_odd, show t-(j-1) = t+1-j by ring]
      exact this
    have e1 := B0 s h b
    have e2 := B0 s' h' b'
    rw [a (j, t+1-j, false) (by simp only [Tri]; omega),
      a (j, t+1-j, true) (by simp only [Tri]; omega)] at e2
    simp only [Prod.snd_sub, Pi.sub_apply, res, hj, and_self, ite_true, map_sub, ← mk_eq g]
    linear_combination e2 - e1 + (mk w (sh t s (2*j-1)) - mk w (sh t s' (2*j-1))) * two0
  · exact ⟨0, by simp [(res_supp t s).2 j hj, (res_supp t s').2 j hj]⟩

/-! ## The symmetry group -/

/-- Shifts of the residues that do not change `F`, for the inner phases of `σ`. -/
def Lam (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m) (σ : State n) :
    AddSubgroup (Res w) where
  carrier := {v | v ∈ Adm w t ∧ ∀ s s', Bal w c s → Bal w c s' → Bd t m s.pos s.dir →
    Bd t m s'.pos s'.dir → (∀ e, Tri (t+1) m e → s.phase e = σ.phase e) →
    (∀ e, Tri (t+1) m e → s'.phase e = σ.phase e) → res w t s' = res w t s + v → F s' = F s}
  zero_mem' := ⟨(Adm w t).zero_mem, fun s s' h h' b b' a a' r =>
    only_res g I t0 tm h h' b b' (fun e he => (a' e he).trans (a e he).symm) (by simpa using r)⟩
  add_mem' := by
    rintro u v ⟨u1, u2⟩ ⟨v1, v2⟩
    refine ⟨(Adm w t).add_mem u1 v1, fun s s' h h' b b' a a' r => ?_⟩
    obtain ⟨p, p1, p2, p3, p4, p5, _⟩ := arrange g I tm h b u u1 s.pos s.dir b 0 0 (by omega)
    have bp : Bd t m p.pos p.dir := by rw [p2, p3]; exact b
    have ap := fun e he => (p4 e he).trans (a e he)
    rw [v2 p s' p1 h' bp b' ap a' (by rw [r, p5, add_assoc]), u2 s p h p1 b bp a ap p5]
  neg_mem' := by
    rintro u ⟨u1, u2⟩
    exact ⟨(Adm w t).neg_mem u1, fun s s' h h' b b' a a' r =>
      (u2 s' s h' h b' b a' a (by rw [r]; abel)).symm⟩

section
variable (g : Good w) (I : Inv w c (Tri t m) F) (t0 : 0 ≤ t) (tm : t < m)

theorem lam_congr {σ σ' : State n} (a : ∀ e, Tri (t+1) m e → σ'.phase e = σ.phase e) (v : Res w) :
    v ∈ Lam g I t0 tm σ' ↔ v ∈ Lam g I t0 tm σ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s s' h h' b b' a1 a2 r => h2 s s' h h' b b'
      (fun e he => (a1 e he).trans (a e he).symm) (fun e he => (a2 e he).trans (a e he).symm) r⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun s s' h h' b b' a1 a2 r => h2 s s' h h' b b'
      (fun e he => (a1 e he).trans (a e he)) (fun e he => (a2 e he).trans (a e he)) r⟩

/-- An excursion of the inner window does not change the symmetry group. -/
theorem lam_trip (tm' : t + 1 < m) {T T' : State n} (hT : Bal w c T) (inn : Tri (t+1) m (read T))
    (ent : ¬ Tri (t+1) m (edge T.pos T.dir.ccw)) (tr : Trip w (Tri (t+1) m) T T') (v : Res w) :
    v ∈ Lam g I t0 tm T ↔ v ∈ Lam g I t0 tm T' := by
  obtain ⟨x, K⟩ := shift g I t0 tm inn ent tr
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s s' h h' b b' a a' r => ?_⟩
    obtain ⟨σ, o1, o2, o3⟩ := exists_bd g hT T.dir.ccw ent
    obtain ⟨q, q1, q2, q3, q4, q5⟩ := K σ o1 o2 o3
    have ad := diff_adm g tm' q1 h q2 b (fun e he => (a e he).trans (q3 e he).symm)
    obtain ⟨p, p1, p2, p3, p4, p5, _⟩ := arrange g I tm o1 o2 _ ad σ.pos σ.dir o2 0 0 (by omega)
    obtain ⟨p', p1', p2', p3', p4', p5', _⟩ := arrange g I tm o1 o2 _ ((Adm w t).add_mem ad h1)
      σ.pos σ.dir o2 0 0 (by omega)
    have bp : Bd t m p.pos p.dir := by rw [p2, p3]; exact o2
    have bp' : Bd t m p'.pos p'.dir := by rw [p2', p3']; exact o2
    have ap := fun e he => (p4 e he).trans (o3 e he)
    have ap' := fun e he => (p4' e he).trans (o3 e he)
    have key := h2 p p' p1 p1' bp bp' ap ap' (by rw [p5, p5']; abel)
    obtain ⟨z, z1, z2, z3, z4, z5⟩ := K p p1 bp ap
    obtain ⟨z', z1', z2', z3', z4', z5'⟩ := K p' p1' bp' ap'
    have e1 : F s = F z := only_res g I t0 tm z1 h z2 b (fun e he => (a e he).trans (z3 e he).symm)
      (by rw [z5, p5, q5]; abel)
    have e2 : F s' = F z' := only_res g I t0 tm z1' h' z2' b'
      (fun e he => (a' e he).trans (z3' e he).symm) (by rw [z5', p5', q5, r]; abel)
    rw [e1, e2, z4, z4', key]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s s' h h' b b' a a' r => ?_⟩
    obtain ⟨z, z1, z2, z3, z4, z5⟩ := K s h b a
    obtain ⟨z', z1', z2', z3', z4', z5'⟩ := K s' h' b' a'
    rw [← z4, ← z4']
    exact h2 z z' z1 z1' z2 z2' z3 z3' (by rw [z5, z5', r]; abel)

/-- What the induction gives for the inner window. -/
def Const (w : ZMod n → Letter) (c : ℤ → ℤ → ZMod 2) (W : Edge → Prop) : Prop :=
  ∀ F : State n → Prop, Inv w c W F → ∀ s s', Bal w c s → Bal w c s' → F s' = F s

/-- The symmetry group is the same for all inner boards. -/
theorem lam_const (tm' : t + 1 < m) (IH : Const w c (Tri (t+1) m)) {σ σ' : State n}
    (h : Bal w c σ) (h' : Bal w c σ') (b : Bd t m σ.pos σ.dir) (b' : Bd t m σ'.pos σ'.dir)
    (v : Res w) (hv : v ∈ Lam g I t0 tm σ) : v ∈ Lam g I t0 tm σ' := by
  have J : Inv w c (Tri (t+1) m)
      (fun s => ∀ s', Trip w (Tri (t+1) m) s s' → v ∈ Lam g I t0 tm s') := by
    constructor
    · intro s hs
      by_cases i : Tri (t+1) m (read s)
      · exact propext (forall_congr' fun s' => by rw [trip_step i])
      · have e0 : (∀ s', Trip w (Tri (t+1) m) s s' → v ∈ Lam g I t0 tm s') ↔ v ∈ Lam g I t0 tm s :=
          ⟨fun h => h s (trip_out i), fun h s' tr => by rwa [trip_unique tr (trip_out i)]⟩
        have e1 : v ∈ Lam g I t0 tm (step w s) ↔ v ∈ Lam g I t0 tm s :=
          lam_congr g I t0 tm (fun e he => step_phase_ne s (fun h => i (h ▸ he))) v
        refine propext (Iff.trans ?_ e0.symm)
        by_cases i' : Tri (t+1) m (read (step w s))
        · rw [← e1]
          have ent : ¬ Tri (t+1) m (edge (step w s).pos (step w s).dir.ccw) := by
            rwa [← read_before (w := w)]
          constructor
          · intro h
            obtain ⟨s', tr⟩ := exists_trip g (tri_finite (t+1) m) (step w s)
            exact (lam_trip g I t0 tm tm' (hs.step g) i' ent tr v).mpr (h s' tr)
          · intro h s' tr
            exact (lam_trip g I t0 tm tm' (hs.step g) i' ent tr v).mp h
        · rw [← e1]
          exact ⟨fun h => h _ (trip_out i'), fun h s' tr => by rwa [trip_unique tr (trip_out i')]⟩
    · intro s s' hs hs' p d a
      have K : ∀ s s' : State n, s'.pos = s.pos → s'.dir = s.dir →
          (∀ e, Tri (t+1) m e → s'.phase e = s.phase e) →
          (∀ r, Trip w (Tri (t+1) m) s r → v ∈ Lam g I t0 tm r) →
          ∀ r, Trip w (Tri (t+1) m) s' r → v ∈ Lam g I t0 tm r := by
        intro s s' p d a h r tr
        obtain ⟨r', tr', _, _, a', _⟩ := trip_agree tr p.symm d.symm (fun e he => (a e he).symm)
        exact (lam_congr g I t0 tm a' v).mp (h r' tr')
      exact propext ⟨K s' s p.symm d.symm (fun e he => (a e he).symm), K s s' p d a⟩
  have far : Bd t m (-1, -1) .N := by simp [Bd, Tri, edge]
  have out : ¬ Tri (t+1) m (edge (-1, -1) .N) := by simp [Tri, edge]
  obtain ⟨r, rc, rp, rd, _⟩ := to_pose g I tm h b (-1, -1) .N far
  obtain ⟨r', rc', rp', rd', _⟩ := to_pose g I tm h' b' (-1, -1) .N far
  have o : ¬ Tri (t+1) m (read r) := by rw [read_eq rp rd]; exact out
  have o' : ¬ Tri (t+1) m (read r') := by rw [read_eq rp' rd']; exact out
  have := IH _ J r r' rc.bal rc'.bal
  have hr : ∀ s', Trip w (Tri (t+1) m) r s' → v ∈ Lam g I t0 tm s' := fun s' tr => by
    rw [trip_unique tr (trip_out o)]; exact (lam_congr g I t0 tm rc.inner v).mpr hv
  rw [← this] at hr
  exact (lam_congr g I t0 tm rc'.inner v).mp (hr r' (trip_out o'))

/-! ## First family -/

theorem GG_adm (k : ℤ) : G w t k + G w t k ∈ Adm w t := by
  unfold G
  split
  · refine ⟨fun i hi => ?_, fun j hj => ?_, fun j => ⟨0, ?_⟩⟩
    · have : ¬ (0 ≤ i ∧ i ≤ t ∧ k = 2*i) := by omega
      simp [this]
    · simp
    · simp
  · refine ⟨fun i hi => ?_, fun j hj => ?_, fun j => ⟨_, rfl⟩⟩
    · simp
    · have : ¬ (1 ≤ j ∧ j ≤ t ∧ k = 2*j-1) := by omega
      simp [this]

include g I in
/-- Step 5, existence: some inner board makes the trip from port `i` end at neither exit `i` nor
exit `i+1`. -/
theorem good_board (tm' : t + 1 < m) {i : ℤ} (i0 : 0 ≤ i) (i1 : i ≤ t) {T0 : State n}
    (h0 : Bal w c T0) (p0 : T0.pos = (i, t+1-i)) (d0 : T0.dir = .E) :
    ∃ T T', Bal w c T ∧ T.pos = (i, t+1-i) ∧ T.dir = .E ∧ Trip w (Tri (t+1) m) T T' ∧
      ¬ (T'.dir = .W ∧ (T'.pos = (i, t+1-i) ∨ T'.pos = (i+1, t-i))) := by
  by_contra no
  push Not at no
  have port : ∀ T : State n, T.pos = (i, t+1-i) → T.dir = .E → Tri (t+1) m (read T) := by
    intro T p d; rw [read_eq p d]; simp only [Tri, edge]; omega
  let S := {s : State n // ∃ T N, Bal w c T ∧ T.pos = (i, t+1-i) ∧ T.dir = .E ∧ s = (step w)^[N] T ∧
    ∀ k ≤ N, Tri (t+1) m (read ((step w)^[k] T))}
  have nxt : ∀ s : S, ∃ s' : S, (∀ e, Tri (t+1) m e → s'.1.phase e = (step w s.1).phase e) ∧
      ((s'.1.pos = (step w s.1).pos ∧ s'.1.dir = (step w s.1).dir) ∨
        ((step w s.1).dir = .W ∧ s'.1.dir = .E)) := by
    rintro ⟨s, T, N, hT, p, d, rfl, inn⟩
    by_cases i' : Tri (t+1) m (read (step w ((step w)^[N] T)))
    · refine ⟨⟨_, T, N+1, hT, p, d, rfl, fun k hk => ?_⟩, fun e _ => ?_, Or.inl ⟨?_, ?_⟩⟩
      · rcases Nat.lt_or_ge N k with h | h
        · obtain rfl : k = N+1 := by omega
          rw [Function.iterate_succ_apply']; exact i'
        · exact inn k h
      all_goals simp only [Function.iterate_succ_apply']
    · have tr : Trip w (Tri (t+1) m) T (step w ((step w)^[N] T)) :=
        ⟨N+1, fun k hk => inn k (by omega), i', by rw [Function.iterate_succ_apply']⟩
      have hs := (iterate_keep g I hT N).1.step g
      obtain ⟨dW, pW⟩ := no T _ hT p d tr
      generalize step w ((step w)^[N] T) = s at *
      have mkS : ∀ r : State n, Bal w c r → r.pos = (i, t+1-i) → r.dir = .E →
          (∀ e, Tri (t+1) m e → r.phase e = s.phase e) → ∃ s' : S,
          (∀ e, Tri (t+1) m e → s'.1.phase e = s.phase e) ∧
          ((s'.1.pos = s.pos ∧ s'.1.dir = s.dir) ∨ (s.dir = .W ∧ s'.1.dir = .E)) := by
        intro r hr pr dr ar
        exact ⟨⟨r, r, 0, hr, pr, dr, rfl, fun k hk => by
          obtain rfl : k = 0 := by omega
          exact port r pr dr⟩, ar, Or.inr ⟨dW, dr⟩⟩
      by_cases h1 : s.pos = (i, t+1-i)
      · exact mkS _ (hs.turn .E) h1 rfl fun _ _ => rfl
      · have h2 : s.pos = (i+1, t-i) := by tauto
        obtain ⟨r, r1, r2, r3, r4⟩ := hop g hs .W .E
        obtain ⟨q, q1, q2, q3, q4⟩ := hop g r1 .S .E
        refine mkS q q1 ?_ q3 fun e he => ?_
        · rw [q2, r2, h2]; simp [go]; ring
        · rw [q4 e, r4 e]
          · rintro rfl; rw [h2] at he; simp only [Tri, edge] at he; omega
          · rintro rfl; rw [r2, h2] at he; simp only [Tri, edge, go] at he; omega
  choose f hf using nxt
  let s0 : S := ⟨T0, T0, 0, h0, p0, d0, rfl, fun k hk => by
    obtain rfl : k = 0 := by omega
    exact port T0 p0 d0⟩
  refine no_endless g (Tri (t+1) m) (tri_finite _ _) (fun k => (f^[k] s0).1) ?_ ?_ ?_
  · intro k
    obtain ⟨s, T, N, hT, p, d, rfl, inn⟩ := f^[k] s0
    exact inn N le_rfl
  · intro k; simp only [Function.iterate_succ_apply']; exact (hf _).1
  · intro k; simp only [Function.iterate_succ_apply']; exact (hf _).2

include g I tm in
/-- A state at port `i` with the inner phases of `σ`. -/
theorem to_port {σ : State n} (h : Bal w c σ) (b : Bd t m σ.pos σ.dir) (i : ℤ) :
    ∃ T, Bal w c T ∧ T.pos = (i, t+1-i) ∧ T.dir = .E ∧
      ∀ e, Tri (t+1) m e → T.phase e = σ.phase e := by
  obtain ⟨r, rc, rp, rd, _⟩ := to_pose g I tm h b (i, t-i) .E (bd_u i)
  obtain ⟨q, q1, q2, q3, q4⟩ := hop g rc.bal .S .E
  refine ⟨q, q1, by rw [q2, rp]; simp [go]; ring, q3, fun e he => ?_⟩
  rw [q4 e, rc.inner e he]
  rintro rfl; rw [rp] at he; simp only [Tri, edge] at he; omega

theorem port_out (i : ℤ) : ¬ Tri (t+1) m (edge (i, t+1-i) .N) := by simp only [Tri, edge]; omega

/-- Step 5: the first family of symmetries, for every inner board. -/
theorem family1 (tm' : t + 1 < m) (IH : Const w c (Tri (t+1) m)) {σ : State n} (h : Bal w c σ)
    (b : Bd t m σ.pos σ.dir) {i : ℤ} (i0 : 0 ≤ i) (i1 : i ≤ t) :
    A w t i + A w t i ∈ Lam g I t0 tm σ := by
  obtain ⟨T0, h0, p0, d0, _⟩ := to_port g I tm h b i
  obtain ⟨T, T', hT, p, d, tr, ex⟩ := good_board g I tm' i0 i1 h0 p0 d0
  obtain ⟨σ1, o1, o2, o3⟩ := exists_bd (t := t) (m := m) g hT .N (by rw [p]; exact port_out i)
  refine lam_const g I t0 tm tm' IH o1 h o2 b _ ((lam_congr g I t0 tm o3 _).mpr ⟨?_, ?_⟩)
  · have := (Adm w t).add_mem (GG_adm (w := w) (t := t) (2*i-1)) (GG_adm (2*i))
    convert this using 1; unfold A; abel
  intro s s' hs hs' bs bs' a a' r
  have fin : ∀ y : Res w, Carry w c t m F s' T' (- A w t i + y) → Carry w c t m F s T' (A w t i + y) →
      F s' = F s := by
    rintro y ⟨q, q1, q2, q3, q4, q5⟩ ⟨z, z1, z2, z3, z4, z5⟩
    rw [← q4, ← z4]
    exact only_res g I t0 tm z1 q1 z2 q2 (fun e he => (q3 e he).trans (z3 e he).symm)
      (by rw [q5, z5, r]; abel)
  have L := left_entry g I t0 tm i0 i1 p d tr hs' bs' a'
  have R := right_entry g I t0 tm i0 i1 p d tr hs bs a
  have inn : Tri (t+1) m (read T) := by rw [read_eq p d]; simp only [Tri, edge]; omega
  rcases exit_pose inn tr with f | ⟨j, j0, j1, hp', hd'⟩
  · exact fin 0 (by simpa using L.1 f) (by simpa using R.1 f)
  · have n1 : j ≠ i := by rintro rfl; exact ex ⟨hd', Or.inl hp'⟩
    have n2 : j ≠ i+1 := by
      rintro rfl; exact ex ⟨hd', Or.inr (by rw [hp']; simp)⟩
    rcases lt_or_gt_of_ne n1 with h | h
    · exact fin _ ((L.2 j j0 j1 hp' hd').2 (by omega)) ((R.2 j j0 j1 hp' hd').2 (by omega))
    · exact fin _ ((L.2 j j0 j1 hp' hd').1 (by omega)) ((R.2 j j0 j1 hp' hd').1 (by omega))

/-! ## Second family -/

include g in
theorem exists_LR : ∃ p, w p = .L ∧ w (p+1) = .R := by
  by_contra no
  push Not at no
  obtain ⟨q, hq, _⟩ := exists_L g 0
  obtain ⟨p, hp⟩ := exists_R g
  have := reach_all (P := fun q => w q = .L) (fun q h => ne_R.mp (no q h)) q hq p
  simp [hp] at this
include g in
theorem exists_RL : ∃ p, w p = .R ∧ w (p+1) = .L := by
  by_contra no
  push Not at no
  obtain ⟨q, hq, _⟩ := exists_L g 0
  obtain ⟨p, hp⟩ := exists_R g
  have := reach_all (P := fun q => w q = .R) (fun q h => ne_L.mp (no q h)) p hp q
  simp [hq] at this

/-- Doubling reaches every residue modulo an odd number. -/
theorem half {R : ℕ} (o : Odd R) (a : ZMod R) : ∃ k : ℕ, k • ((1 : ZMod R) + 1) = a := by
  obtain ⟨r, hr⟩ := o
  have : NeZero R := ⟨by omega⟩
  refine ⟨a.val * (r+1), ?_⟩
  have z : ((2*r+1 : ℕ) : ZMod R) = 0 := by rw [← hr]; exact ZMod.natCast_self R
  push_cast at z
  rw [nsmul_eq_mul]; push_cast [ZMod.natCast_zmod_val]
  linear_combination a * z

theorem A_fst {i : ℤ} (i0 : 0 ≤ i) (i1 : i ≤ t) : (A w t i).1 i = 1 := by
  have e : (2*i-1) % 2 ≠ 0 := by omega
  simp [A, G, e, i0, i1]

theorem AB (i : ℤ) : A w t i - B w t (i+1) = G w t (2*i-1) - G w t (2*i+1) := by
  unfold A B
  rw [show 2*(i+1)-2 = 2*i by ring, show 2*(i+1)-1 = 2*i+1 by ring]; abel

/-- Step 6: the second family of symmetries, for every inner board. This uses that the number of
`R`'s is odd. -/
theorem family2 (odd : Odd (count w .R n)) (tm' : t + 1 < m) (IH : Const w c (Tri (t+1) m))
    {σ : State n} (h : Bal w c σ) (b : Bd t m σ.pos σ.dir) {i : ℤ} (i0 : 0 ≤ i) (i1 : i < t) :
    (A w t i - B w t (i+1)) + (A w t i - B w t (i+1)) ∈ Lam g I t0 tm σ := by
  classical
  obtain ⟨T0, h0, p0, d0, _⟩ := to_port g I tm h b i
  choose L hL using fun β => exists_L g β
  let e1 : Edge := (i, t+1-i, false)
  let e2 : Edge := (i+1, t-i, true)
  let T : State n := ⟨fun e => if e = e1 ∨ e = e2 then L (mk w (T0.phase e)) else T0.phase e,
    (i, t+1-i), .E⟩
  have hT : Bal w c T := h0.same p0.symm fun e => by
    by_cases he : e = e1 ∨ e = e2
    · simp only [T, he, ite_true, (hL _).2]
    · simp only [T, he, ite_false]
  have r1 : read T = e1 := rfl
  have l1 : w (T.phase (read T)) = .L := by rw [r1]; simp [T, (hL _).1]
  obtain ⟨p1, p1'⟩ := step_L l1
  have p1 : (step w T).pos = (i+1, t+1-i) := by rw [p1]; rfl
  have p1' : (step w T).dir = .N := by rw [p1']; rfl
  have r2 : read (step w T) = e2 := by rw [read_eq p1 p1']; simp [edge, e2]; ring
  have l2 : w ((step w T).phase (read (step w T))) = .L := by
    rw [r2, step_phase_ne _ (by rw [r1]; simp [e1, e2])]; simp [T, (hL _).1]
  obtain ⟨p2, p2'⟩ := step_L l2
  have p2 : (step w (step w T)).pos = (i+1, t+1-(i+1)) := by rw [p2, p1, p1']; simp [go]; ring
  have p2' : (step w (step w T)).dir = .W := by rw [p2', p1']; rfl
  have tr : Trip w (Tri (t+1) m) T (step w (step w T)) := by
    refine ⟨2, fun k hk => ?_, ?_, rfl⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · show Tri (t+1) m (read T); rw [r1]; simp only [Tri, e1]; omega
      · show Tri (t+1) m (read (step w T)); rw [r2]; simp only [Tri, e2]; omega
    · rw [read_eq p2 p2']; simp only [Tri, edge]; omega
  obtain ⟨σ1, o1, o2, o3⟩ := exists_bd (t := t) (m := m) g hT .N (port_out i)
  refine lam_const g I t0 tm tm' IH o1 h o2 b _ ((lam_congr g I t0 tm o3 _).mpr ⟨?_, ?_⟩)
  · rw [AB]
    have := (Adm w t).sub_mem (GG_adm (w := w) (t := t) (2*i-1)) (GG_adm (2*i+1))
    convert this using 1; abel
  have fam := (lam_congr g I t0 tm o3 _).mp (family1 g I t0 tm tm' IH o1 o2 i0 i1.le)
  obtain ⟨p, pL, pR⟩ := exists_LR g
  obtain ⟨z, zR, zL⟩ := exists_RL g
  -- The comparison on one slice of the residues.
  have slice : ∀ s s' : State n, Bal w c s → Bal w c s' → Bd t m s.pos s.dir → Bd t m s'.pos s'.dir →
      (∀ e, Tri (t+1) m e → s.phase e = T.phase e) → (∀ e, Tri (t+1) m e → s'.phase e = T.phase e) →
      res w t s' = res w t s + ((A w t i - B w t (i+1)) + (A w t i - B w t (i+1))) →
      (res w t s).1 i = clock w .R z - clock w .R p → F s' = F s := by
    intro s s' hs hs' bs bs' a a' r sl
    obtain ⟨q, q1, q2, q3, q4, q5⟩ :=
      ((left_entry g I t0 tm i0 i1.le rfl rfl tr hs' bs' a').2 (i+1) (by omega) (by omega) p2 p2').1
        le_rfl
    obtain ⟨u, u1, u2, u3, u4, u5, u6, u7, u8⟩ := arrange g I tm hs bs 0 (Adm w t).zero_mem
      (i, t-i) .E (bd_u _) (2*i) p (by omega)
    rw [add_zero] at u5
    have Fu : F u = F s := only_res g I t0 tm hs u1 bs (by rw [u2, u3]; exact bd_u _) u4 u5
    have uz : sh t u (2*i+1) = z := by
      have l := u7 (2*i+1) (by omega) (by omega)
      rw [add_sub_cancel_right, gl_even] at l
      have gt := gate_res (w := w) (t := t) u (k := 2*i) (by omega) (by omega)
      simp only [Gate] at gt
      rw [ite_eq_left (by omega), show 2*i/2 = i by omega, u5, sl, u6] at gt
      exact phase_unique w .R l zR (by linear_combination gt)
    obtain ⟨v, v1, v2, v3, v4, v5⟩ := enterR g I u1 i0 i1.le u2 u3 (by rw [uz]; exact zR)
      (by rw [u6]; exact pL)
    obtain ⟨x, x1, x2, x3, x4, x5, x6, x7⟩ := ride g I tr v1.bal v2 v3
      (fun e he => ((v1.inner e he).trans (u4 e he)).trans (a e he))
    obtain ⟨y, y1, y2, y3, y4, y5⟩ := exitB g I x1 (j := i+1) (by omega) (by omega)
      (x3.trans p2) (x4.trans p2')
      (by rw [x6, v5, show 2*(i+1)-1 = 2*i+1 by ring, ite_eq_left (by omega), uz]; exact zL)
      (by rw [x6, v5, show 2*(i+1)-2 = 2*i by ring, ite_eq_left (by omega), u6]; exact pR)
    have Fy : F y = F s := ((y4.trans x2).trans v1.F).trans Fu
    rw [← q4, ← Fy]
    exact only_res g I t0 tm y1 q1 y2 q2
      (fun e he => (q3 e he).trans ((y3 e he).trans (x5 e he)).symm)
      (by rw [q5, y5, x7, v4, u5, r]; abel)
  intro s s' hs hs' bs bs' a a' r
  obtain ⟨k, hk⟩ := half odd (clock w .R z - clock w .R p - (res w t s).1 i)
  have mem := (Lam g I t0 tm T).nsmul_mem fam k
  obtain ⟨q, q1, q2, q3, q4, q5, _⟩ := arrange g I tm hs bs _ mem.1 s.pos s.dir bs 0 0 (by omega)
  obtain ⟨q', q1', q2', q3', q4', q5', _⟩ := arrange g I tm hs' bs' _ mem.1 s'.pos s'.dir bs' 0 0
    (by omega)
  have bq : Bd t m q.pos q.dir := by rw [q2, q3]; exact bs
  have bq' : Bd t m q'.pos q'.dir := by rw [q2', q3']; exact bs'
  have aq := fun e he => (q4 e he).trans (a e he)
  have aq' := fun e he => (q4' e he).trans (a' e he)
  have E1 := mem.2 s q hs q1 bs bq a aq q5
  have E2 := mem.2 s' q' hs' q1' bs' bq' a' aq' q5'
  rw [← E1, ← E2]
  refine slice q q' q1 q1' bq bq' aq aq' (by rw [q5, q5', r]; abel) ?_
  rw [q5]
  simp only [Prod.fst_add, Pi.add_apply, Prod.smul_fst, Pi.smul_apply, A_fst i0 i1.le, hk]
  ring

/-! ## Generation -/

/-- Step 7: the two families generate every allowed shift. -/
theorem lam_top (odd : Odd (count w .R n)) (tm' : t + 1 < m) (IH : Const w c (Tri (t+1) m))
    {σ : State n} (h : Bal w c σ) (b : Bd t m σ.pos σ.dir) {v : Res w} (hv : v ∈ Adm w t) :
    v ∈ Lam g I t0 tm σ := by
  have : NeZero (count w .L n) := ⟨g.L_pos.ne'⟩
  have : NeZero (count w .R n) := ⟨g.R_pos.ne'⟩
  have two : ∀ N : ℕ, (N : ℤ) ≤ t → G w t (2*N-1) + G w t (2*N-1) ∈ Lam g I t0 tm σ := by
    intro N
    induction N with
    | zero => intro _; simp [G_low, (Lam g I t0 tm σ).zero_mem]
    | succ N ih =>
      intro hN; push_cast at hN ⊢
      have f := family2 g I t0 tm odd tm' IH h b (i := N) (by omega) (by omega)
      rw [AB] at f
      have := (Lam g I t0 tm σ).sub_mem (ih (by omega)) f
      convert this using 1
      rw [show 2*((N:ℤ)+1)-1 = 2*N+1 by ring]; abel
  have gam : ∀ j, 0 ≤ j → j ≤ t → G w t (2*j-1) + G w t (2*j-1) ∈ Lam g I t0 tm σ := fun j j0 j1 => by
    have := two j.toNat (by omega); rwa [Int.toNat_of_nonneg j0] at this
  have del : ∀ i, 0 ≤ i → i ≤ t → G w t (2*i) ∈ Lam g I t0 tm σ := by
    intro i i0 i1
    have a := (Lam g I t0 tm σ).sub_mem (family1 g I t0 tm tm' IH h b i0 i1) (gam i i0 i1)
    have e : A w t i + A w t i - (G w t (2*i-1) + G w t (2*i-1)) = G w t (2*i) + G w t (2*i) := by
      unfold A; abel
    rw [e] at a
    obtain ⟨k, hk⟩ := half odd 1
    have := (Lam g I t0 tm σ).nsmul_mem a k
    convert this using 1
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp only [G, show 2*i % 2 = 0 by omega, ite_true, Prod.smul_fst, Prod.fst_add, Pi.smul_apply,
        Pi.add_apply]
      split
      · exact hk.symm
      · simp
    · simp [G]
  obtain ⟨v1, v2, v3⟩ := hv
  choose x hx using v3
  have e : v = ∑ i ∈ Finset.Icc 0 t, (v.1 i).val • G w t (2*i) +
      ∑ j ∈ Finset.Icc 1 t, (x j).val • (G w t (2*j-1) + G w t (2*j-1)) := by
    have odd' : ∀ j : ℤ, ¬ (2*j-1) % 2 = 0 := fun j => by omega
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp only [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Prod.smul_fst,
        Pi.smul_apply, G, odd', ite_false, show ∀ i : ℤ, 2*i % 2 = 0 from fun i => by omega, ite_true]
      rw [Finset.sum_eq_zero (s := Finset.Icc 1 t) (by intros; simp), add_zero]
      by_cases hi : 0 ≤ i ∧ i ≤ t
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro j _ hj; rw [ite_eq_right (by omega), smul_zero]
        · intro h; simp at h; omega
      · rw [v1 i hi, Finset.sum_eq_zero]
        intro j _; rw [ite_eq_right (by omega), smul_zero]
    · simp only [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply, Prod.smul_snd,
        Pi.smul_apply, G, odd', ite_false, show ∀ i : ℤ, 2*i % 2 = 0 from fun i => by omega, ite_true]
      rw [Finset.sum_eq_zero (s := Finset.Icc 0 t) (by intros; simp), zero_add]
      by_cases hj : 1 ≤ j ∧ j ≤ t
      · rw [Finset.sum_eq_single j]
        · simp [hj, hx]
        · intro i _ hi; rw [ite_eq_right (by omega)]; simp
        · intro h; simp at h; omega
      · rw [v2 j hj, Finset.sum_eq_zero]
        intro i _; rw [ite_eq_right (by omega)]; simp
  rw [e]
  refine (Lam g I t0 tm σ).add_mem ((Lam g I t0 tm σ).sum_mem fun i hi => ?_)
    ((Lam g I t0 tm σ).sum_mem fun j hj => ?_)
  · rw [Finset.mem_Icc] at hi; exact (Lam g I t0 tm σ).nsmul_mem (del i hi.1 hi.2) _
  · rw [Finset.mem_Icc] at hj; exact (Lam g I t0 tm σ).nsmul_mem (gam j (by omega) hj.2) _

/-! ## The induction -/

include g I t0 tm in
/-- `F` depends on the inner phases alone, at poses next to a free edge. -/
theorem inner_only (odd : Odd (count w .R n)) (tm' : t + 1 < m) (IH : Const w c (Tri (t+1) m))
    {s s' : State n} (h : Bal w c s) (h' : Bal w c s') (b : Bd t m s.pos s.dir)
    (b' : Bd t m s'.pos s'.dir) (a : ∀ e, Tri (t+1) m e → s'.phase e = s.phase e) : F s' = F s :=
  (lam_top g I t0 tm odd tm' IH h b (diff_adm g tm' h h' b b' a)).2 s s' h h' b b' (fun _ _ => rfl) a
    (by abel)

include g I t0 tm in
/-- The same at every pose reading outside the inner window. -/
theorem outside_only (odd : Odd (count w .R n)) (tm' : t + 1 < m) (IH : Const w c (Tri (t+1) m))
    (N : ℕ) : ∀ s σ : State n, Bal w c s → ¬ Tri (t+1) m (read s) →
      ¬ Tri t m (read ((step w)^[N] s)) → Bal w c σ → Bd t m σ.pos σ.dir →
      (∀ e, Tri (t+1) m e → σ.phase e = s.phase e) → F s = F σ := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s σ h o f hσ b a
    by_cases f0 : Tri t m (read s)
    · rcases N with _ | N
      · exact absurd f0 f
      have hs := h.step g
      have a1 : ∀ e, Tri (t+1) m e → σ.phase e = (step w s).phase e := fun e he => by
        rw [step_phase_ne s (fun h => o (h ▸ he))]; exact a e he
      rw [← I.step s h]
      by_cases i : Tri (t+1) m (read (step w s))
      · obtain ⟨s2, tr⟩ := exists_trip g (tri_finite (t+1) m) (step w s)
        have ent : ¬ Tri (t+1) m (edge (step w s).pos (step w s).dir.ccw) := by
          rwa [← read_before (w := w)]
        obtain ⟨x, K⟩ := shift g I t0 tm i ent tr
        obtain ⟨σ', q1, q2, q3, q4, _⟩ := K σ hσ b a1
        have k := trip_keep g I hs tr
        obtain ⟨M, i', o', rfl⟩ := tr
        have hM : M ≤ N := by
          by_contra h'
          exact f (tri_mono (i' N (by omega)))
        rw [← k.2, ← q4]
        refine ih (N-M) (by omega) _ σ' k.1 o' ?_ q1 q2 q3
        rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hM]
      · exact ih N (by omega) _ σ hs i f hσ b a1
    · exact inner_only g I t0 tm odd tm' IH hσ h b (Or.inl f0) fun e he => (a e he).symm

include g I t0 tm in
/-- `F` is also a property of the inner window. -/
theorem inv_inner (odd : Odd (count w .R n)) (tm' : t + 1 < m) (IH : Const w c (Tri (t+1) m)) :
    Inv w c (Tri (t+1) m) F := by
  refine ⟨I.step, fun s s' h h' p d a => ?_⟩
  obtain ⟨r, tr⟩ := exists_trip g (tri_finite (t+1) m) s
  obtain ⟨r', tr', p', d', a', _⟩ := trip_agree tr p d a
  have k := trip_keep g I h tr
  have k' := trip_keep g I h' tr'
  have o : ¬ Tri (t+1) m (read r) := by obtain ⟨_, _, o, _⟩ := tr; exact o
  have o' : ¬ Tri (t+1) m (read r') := by obtain ⟨_, _, o, _⟩ := tr'; exact o
  obtain ⟨σ, o1, o2, o3⟩ := exists_bd g k.1 r.dir o
  obtain ⟨_, N, _, f, rfl⟩ := exists_trip g (tri_finite t m) r
  obtain ⟨_, N', _, f', rfl⟩ := exists_trip g (tri_finite t m) r'
  rw [← k.2, ← k'.2, outside_only g I t0 tm odd tm' IH N r σ k.1 o f o1 o2 o3,
    outside_only g I t0 tm odd tm' IH N' r' σ k'.1 o' f' o1 o2 fun e he => (o3 e he).trans (a' e he).symm]

end

/-- Finite-window connectivity for the truncated triangles. -/
theorem tri_const (g : Good w) (odd : Odd (count w .R n)) (d : ℕ) :
    ∀ t : ℤ, 0 ≤ t → t + d + 1 = m → Const w c (Tri t m) := by
  induction d with
  | zero =>
    intro t t0 hm F I s s' h h'
    obtain rfl : m = t+1 := by simpa using hm.symm
    obtain ⟨r, tr⟩ := exists_trip g (tri_finite t (t+1)) s
    obtain ⟨r', tr'⟩ := exists_trip g (tri_finite t (t+1)) s'
    have k := trip_keep g I h tr
    have k' := trip_keep g I h' tr'
    obtain ⟨_, _, o, _⟩ := tr
    obtain ⟨_, _, o', _⟩ := tr'
    rw [← k.2, ← k'.2]
    exact last_outer g I k.1 k'.1 (Or.inl o) (Or.inl o')
  | succ d ih =>
    intro t t0 hm F I s s' h h'
    push_cast at hm
    have IH := ih (t+1) (by omega) (by omega)
    exact IH F (inv_inner g I t0 (by omega) odd (by omega) IH) s s' h h'

end I55
