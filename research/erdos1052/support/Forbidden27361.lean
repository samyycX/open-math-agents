import ForestAll9088

/-! The non-Mersenne forest with the repeated prime 27361 excluded from simple paths. -/

-- Component: lean/FiberNumeric.lean
namespace E1052Avoid27361Fiber

def wheel : ℕ := 48229106993824266975435944947725406426199731516939250986996447922255767197349850559452203374174281563698996504744426103883488064404478106877586314293629083449975694966806780884275095317554398981857907250587132310097345265242146609295955720665574546704991752701361409373809950756590840504911787169480510354977531497217907626657355297927296292039422340473122761970961357884979313261441460308082079115378179289665636751828141176632958356289763280097251173581280836191587437986010607395847678166582549830224962756720132789747211995452074928988144898357813113046425284455494124492635836903141510637763397395311985277018875214737432836508584301942909243771530703872528033772625260453087101086116437066004186480822399887696501015519596667431969366562975646050861089785878247749485660889716503106927286402109201165527735851567633812998824726128192445


def scale : ℕ := 4194304

def allowedBase (q : ℕ) : Bool :=
  q%3 == 1 && (q+1)%5 != 0 && (q+1)%7 != 0 && (q+1)%31 != 0 &&
  (q+1)%223 != 0 && q.gcd wheel == 1

def allowed (q : ℕ) : Bool := allowedBase q && q != 27361

def ceilingQuotient (n d : ℕ) : ℕ := (n+d-1)/d

def maxLevels (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (maxLevels f n) (f (n+1))

def sumLevels (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumLevels f n + f (n+1)

def cap : ℕ → ℕ → ℕ
  | 0, _ => 2*scale
  | d+1, p =>
    if 2^54 < p then 2*scale else
    scale + max (2*scale/512) (maxLevels (fun k =>
      let q := 2^k*p-1
      if allowed q then ceilingQuotient (cap d q) (2^k) else 0) 8)

def primeWeight (z : ℕ) : ℕ :=
  2*scale/1024 + sumLevels (fun k =>
    let q := 2^k*z-1
    if allowed q then ceilingQuotient (cap 5 q) (2^k) else 0) 10

def linearComparison (w z a d : ℕ) : Bool :=
  w*10000000000 ≤ scale*(10000000*a+d*z)

def localBounds (z : ℕ) : Bool :=
  let w := primeWeight z
  (z != 6841 || w ≤ 4778129) &&
  (z != 10321 || w ≤ 4634946) &&
  (z != 35311 || w ≤ 4678976) &&
  (z != 212851 || w ≤ 4802900) &&
  (z < 36724 || z == 212851 || linearComparison w z 1059 2000) &&
  (z == 6841 || z == 10321 || z == 35311 || z == 212851 || linearComparison w z 1098 1500) &&
  (z < 6302 || z == 6841 || linearComparison w z 1123 1800)

end E1052Avoid27361Fiber

-- Component: lean/FiberCore.body
namespace E1052Avoid27361Fiber

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem wheel_dvd_factorial : wheel ∣ (2000:ℕ).factorial := by decide

theorem allowed_of_good {q : ℕ} (hp : q.Prime) (hq : 2000 < q)
    (h3 : q%3=1) (h5 : ¬5∣q+1) (h7 : ¬7∣q+1) (h31 : ¬31∣q+1)
    (h223 : ¬223∣q+1) (hne : q ≠ 27361) : allowed q = true := by
  simp only [allowed,Bool.and_eq_true,bne_iff_ne]
  refine ⟨?_, hne⟩
  have hc : q.Coprime wheel := hp.coprime_iff_not_dvd.mpr fun h =>
    (Nat.not_le.mpr hq) (hp.dvd_factorial.mp (h.trans wheel_dvd_factorial))
  simp only [allowedBase,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨h3,fun h => h5 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h7 (Nat.dvd_of_mod_eq_zero h)⟩,fun h => h31 (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => h223 (Nat.dvd_of_mod_eq_zero h)⟩,hc⟩

theorem allowed_mod_three {q : ℕ} (h : allowed q = true) : q % 3 = 1 := by
  simp only [allowed,Bool.and_eq_true] at h
  have h := h.1
  simp only [allowedBase,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact h.1.1.1.1.1

theorem allowed_coprime {q : ℕ} (h : allowed q = true) : q.Coprime wheel := by
  simp only [allowed,Bool.and_eq_true] at h
  have h := h.1
  simp only [allowedBase,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact h.2

theorem maxLevels_le {f : ℕ → ℕ} {n m : ℕ} (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ m) :
    maxLevels f n ≤ m := by
  induction n with
  | zero => simp [maxLevels]
  | succ n ih =>
    exact max_le (ih (fun k hk hu => h k hk (by omega))) (h _ (by omega) le_rfl)

theorem le_maxLevels {f : ℕ → ℕ} {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) : f k ≤ maxLevels f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n+1
    · subst k
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem ceilingQuotient_le {n d t : ℕ} (hd : 0 < d) (h : n ≤ d*t) : ceilingQuotient n d ≤ t :=
  (ceilDiv_le_iff_le_mul hd).mpr h

theorem le_mul_ceilingQuotient {n d : ℕ} (hd : 0 < d) : n ≤ d*ceilingQuotient n d :=
  (ceilDiv_le_iff_le_mul hd).mp (le_refl (ceilingQuotient n d))

theorem cap_bounds (depth p : ℕ) : scale ≤ cap depth p ∧ cap depth p ≤ 2*scale := by
  induction depth generalizing p with
  | zero => simp only [cap]; omega
  | succ depth ih =>
    rw [cap]
    split
    · omega
    · constructor
      · omega
      · have hb : 2*scale/512 ≤ scale := by decide
        have hc : ∀ k, 1 ≤ k → k ≤ 8 →
            (if allowed (2^k*p-1) then ceilingQuotient (cap depth (2^k*p-1)) (2^k) else 0) ≤ scale := by
          intro k hk _
          split
          · apply ceilingQuotient_le (by positivity)
            exact (ih _).2.trans (Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) hk))
          · omega
        exact (Nat.add_le_add_left (max_le hb (maxLevels_le hc)) _).trans (by omega)

end E1052Avoid27361Fiber

-- Component: lean/FiberPath.body
namespace E1052Avoid27361Fiber

def FiberEdge (p q : ℕ) : Prop :=
  allowed q = true ∧ ∃ m : ℕ, 2 ≤ m ∧ q+1 = m*p ∧
    (512 ≤ m ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ m = 2^k)

theorem edge_of_selected_info {p q : ℕ} (hq : allowed q=true)
    (h : ∃ m : ℕ, 2 ≤ m ∧ q+1=m*p ∧
      (2048 ≤ m ∨ ∃ k ∈ Finset.Icc 1 10, m=2^k)) : FiberEdge p q := by
  obtain ⟨m,hm,he,hmul⟩ := h
  refine ⟨hq,m,hm,he,?_⟩
  rcases hmul with large | ⟨k,hk,rfl⟩
  · exact Or.inl (by omega)
  · by_cases h8 : k≤8
    · exact Or.inr ⟨k,(Finset.mem_Icc.mp hk).1,h8,rfl⟩
    · exact Or.inl (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 9≤k))

theorem coefficient_paid {d p q m : ℕ} (hm : 2 ≤ m) (hrel : q+1=m*p)
    (hcase : 512 ≤ m ∨ ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ m=2^k) (hq : allowed q = true) :
    m*scale + cap d q ≤ m*cap (d+1) p := by
  have h2 := (cap_bounds d q).2
  rw [cap]
  split
  · have h' : cap d q ≤ m*scale := h2.trans (Nat.mul_le_mul_right scale hm)
    rw [show 2*scale = scale+scale by omega,Nat.mul_add]
    omega
  · rw [Nat.mul_add]
    apply Nat.add_le_add_left
    rcases hcase with hlarge | ⟨k,hk,hk8,rfl⟩
    · apply le_trans _ (Nat.mul_le_mul_left m (le_max_left _ _))
      have hmul := Nat.mul_le_mul_right (2*scale/512) hlarge
      exact le_trans h2 (le_trans (by decide : 2*scale ≤ 512*(2*scale/512)) hmul)
    · have hval : 2^k*p-1=q := by omega
      have hmax := @le_maxLevels (fun j =>
        if allowed (2^j*p-1) then ceilingQuotient (cap d (2^j*p-1)) (2^j) else 0) k 8 hk hk8
      simp only [hval,hq,if_true] at hmax
      exact (le_mul_ceilingQuotient (by positivity : 0 < 2^k)).trans
        (Nat.mul_le_mul_left _ (hmax.trans (le_max_right _ _)))

theorem cap_path {r : ℕ} {xs : List ℕ} (depth : ℕ) (hr : 2 ≤ r)
    (hedges : List.IsChain FiberEdge (r::xs)) :
    E1052ThickPaths.pathAbundance r xs ≤
      1+((cap depth r:ℕ):ℚ)/(scale:ℚ)/((r:ℚ)-1) := by
  have hgeo : List.IsChain (fun p q : ℕ => 2*p≤q+1) (r::xs) := by
    apply hedges.imp
    intro p q e
    obtain ⟨m,hm,he,_⟩ := e.2
    exact he ▸ Nat.mul_le_mul_right p hm
  have fallback := E1052ThickPaths.geometry_cap hr hgeo
  have hs : 0 < (scale:ℚ) := by decide
  have hrq : (2:ℚ) ≤ r := by exact_mod_cast hr
  have hrn : 0 < (r:ℚ)-1 := by linarith
  induction depth generalizing r xs with
  | zero =>
    norm_num [cap,scale]
    exact fallback
  | succ d ih =>
    cases xs with
    | nil =>
      have hc : (scale:ℚ) ≤ cap (d+1) r := by exact_mod_cast (cap_bounds (d+1) r).1
      simp only [E1052ThickPaths.pathAbundance,List.map_cons,List.map_nil,List.prod_cons,
        List.prod_nil,mul_one]
      apply add_le_add_right
      have hA : 1 ≤ ((cap (d+1) r:ℕ):ℚ)/scale := (one_le_div hs).mpr hc
      apply le_trans _ (div_le_div_of_nonneg_right hA hrn.le)
      exact one_div_le_one_div_of_le hrn (by linarith)
    | cons q ys =>
      have he := (List.isChain_cons_cons.mp hedges).1
      have tail := (List.isChain_cons_cons.mp hedges).2
      obtain ⟨m,hm,hrel,hcase⟩ := he.2
      have hq : 2 ≤ q := by nlinarith
      have ti := ih hq tail
      have htailgeo := (List.isChain_cons_cons.mp hgeo).2
      have hq1 : 0 < (q:ℚ)-1 := by
        have hh : (2:ℚ) ≤ q := by exact_mod_cast hq
        linarith
      specialize ti htailgeo (E1052ThickPaths.geometry_cap hq htailgeo) (by exact_mod_cast hq) hq1
      have hc : ((cap d q:ℕ):ℚ)/scale ≤ 2 := (div_le_iff₀ hs).mpr (by exact_mod_cast (cap_bounds d q).2)
      have st := E1052ThickPaths.coefficient_step hr hm hrel (by positivity)
        hc
      have paid := coefficient_paid (d:=d) hm hrel hcase he.1
      have hp' : (m:ℚ)*scale + cap d q ≤ (m:ℚ)*cap (d+1) r := by exact_mod_cast paid
      have hm' : 0 < (m:ℚ) := by exact_mod_cast (by omega : 0 < m)
      have hx : 1+((cap d q:ℕ):ℚ)/scale/m ≤ ((cap (d+1) r:ℕ):ℚ)/scale := by
        field_simp [ne_of_gt hs,ne_of_gt hm']
        nlinarith only [hp']
      dsimp only [E1052ThickPaths.pathAbundance] at ti ⊢
      rw [List.map_cons,List.prod_cons]
      exact (mul_le_mul_of_nonneg_left ti (by positivity)).trans
        (st.trans (add_le_add_right (div_le_div_of_nonneg_right hx hrn.le) _))

end E1052Avoid27361Fiber

-- Component: lean/FiberSum.body
namespace E1052Avoid27361Fiber

open scoped BigOperators

theorem sumLevels_icc (f : ℕ → ℕ) (n : ℕ) :
    sumLevels f n = ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp [sumLevels]
  | succ n ih => rw [sumLevels,ih,Finset.sum_Icc_succ_top (by omega)]

theorem coefficient_sum {z : ℕ} {K : Finset ℕ}
    (hK : ∀ k ∈ K, 1 ≤ k ∧ allowed (2^k*z-1)=true) :
    (∑ k ∈ K, ((cap 5 (2^k*z-1):ℕ):ℚ)/(scale:ℚ)/(2:ℚ)^k) ≤
      (primeWeight z:ℚ)/scale := by
  classical
  let f := fun k : ℕ =>
    if allowed (2^k*z-1) then ceilingQuotient (cap 5 (2^k*z-1)) (2^k) else 0
  let w := fun k : ℕ => ((cap 5 (2^k*z-1):ℕ):ℚ)/(scale:ℚ)/(2:ℚ)^k
  change (∑ k ∈ K, w k) ≤ ((2*scale/1024 + sumLevels f 10:ℕ):ℚ)/scale
  have hs : 0 < (scale:ℚ) := by decide
  have ht : (∑ k ∈ K.filter (fun k => 10<k),w k) ≤ (2:ℚ)/2^10 := by
    calc
      _ ≤ ∑ k ∈ K.filter (fun k => 10<k), 2*(1/(2:ℚ)^k) := by
        apply Finset.sum_le_sum
        intro k _
        have hc : ((cap 5 (2^k*z-1):ℕ):ℚ)/scale ≤ 2 := (div_le_iff₀ hs).mpr
          (by exact_mod_cast (cap_bounds 5 (2^k*z-1)).2)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (2:ℚ)^k)
      _ = 2 * ∑ k ∈ K.filter (fun k => 10<k), 1/(2:ℚ)^k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2*(1/2^10) :=
        mul_le_mul_of_nonneg_left (E1052ThickFibers.dyadic_tail (K:=K) 10) (by norm_num : 0≤(2:ℚ))
      _ = 2/2^10 := by norm_num
  have hm : (K.filter fun k => ¬10<k) ⊆ Finset.Icc 1 10 := by
    intro k hk
    obtain ⟨h'k,hnot⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_Icc.mpr ⟨(hK k h'k).1,by omega⟩
  have hhead : (∑ k ∈ K.filter (fun k => ¬10<k),w k) ≤ (sumLevels f 10 : ℕ)/ (scale:ℚ) := by
    calc
      _ ≤ ∑ k ∈ K.filter (fun k => ¬10<k),(f k:ℚ)/scale := by
        apply Finset.sum_le_sum
        intro k hk
        have ha := (hK k (Finset.mem_filter.mp hk).1).2
        simp only [w,f,ha,if_true]
        rw [div_right_comm]
        apply div_le_div_of_nonneg_right _ hs.le
        apply (div_le_iff₀ (by positivity)).mpr
        have hx : ((cap 5 (2^k*z-1):ℕ):ℚ) ≤ (2:ℚ)^k*(ceilingQuotient (cap 5 (2^k*z-1)) (2^k):ℚ) := by
          exact_mod_cast @le_mul_ceilingQuotient (cap 5 (2^k*z-1)) (2^k) (by positivity)
        exact hx.trans_eq (mul_comm _ _)
      _ ≤ ∑ k ∈ Finset.Icc 1 10,(f k:ℚ)/scale :=
        Finset.sum_le_sum_of_subset_of_nonneg hm fun k _ _ => by positivity
      _ = (sumLevels f 10 : ℕ)/(scale:ℚ) := by
        rw [sumLevels_icc, Nat.cast_sum]
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
  rw [← Finset.sum_filter_add_sum_filter_not K (fun k => 10<k) w]
  apply (add_le_add ht hhead).trans
  rw [Nat.cast_add,add_div]
  norm_num [scale]

end E1052Avoid27361Fiber

-- Component: lean/FiberTriple.body
namespace E1052Avoid27361Fiber

theorem ceilingQuotient_mono {a b d : ℕ} (h : a ≤ b) :
    ceilingQuotient a d ≤ ceilingQuotient b d :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

theorem sumLevels_le {f g : ℕ → ℕ} {n : ℕ}
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) : sumLevels f n ≤ sumLevels g n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.add_le_add (ih fun k hk hku => h k hk (by omega)) (h _ (by omega) le_rfl)

theorem shift_mod (z k : ℕ) (hz : 0 < z) :
    (2^k*z-1)%3 = (2^k*(z%3)+2)%3 := by
  have hp : 0 < 2^k*z := by positivity
  have he : 2^k*z-1+3 = 2^k*z+2 := by omega
  calc
    _ = (2^k*z+2)%3 := by omega
    _ = _ := by simp [Nat.add_mod,Nat.mul_mod]

theorem cap_no_double {p d : ℕ} (hp : p ≤ 2^54) (h2 : allowed (2*p-1) = false)
    (h4 : allowed (4*p-1) = false) : cap (d+1) p ≤ scale+(scale/4) := by
  rw [cap,if_neg (by omega)]
  apply Nat.add_le_add_left
  apply max_le (by decide)
  apply maxLevels_le
  intro k hk _
  by_cases h1 : k=1
  · subst k
    simp [h2]
  by_cases hk2 : k=2
  · subst k
    simp [show (2:ℕ)^2=4 by decide,h4]
  dsimp only
  split
  · apply ceilingQuotient_le (by positivity)
    have hge : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3≤k)
    exact (cap_bounds _ _).2.trans ((by decide : 2*scale ≤ 8*(scale/4)).trans (Nat.mul_le_mul_right _ hge))
  · omega

def residueTerm (r first k : ℕ) : ℕ :=
  if (2^k*r+2)%3=1 then
    if k=1 then first else ceilingQuotient (2*scale) (2^k)
  else 0

theorem weight_template {z r first : ℕ}
    (hz : 0 < z) (hr : z%3=r)
    (h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ first) :
    primeWeight z ≤ 2*scale/1024 + sumLevels (residueTerm r first) 10 := by
  apply Nat.add_le_add_left
  apply sumLevels_le
  intro k hk hku
  unfold residueTerm
  split
  · split
    · rename_i e
      subst k
      simpa using h1
    · dsimp only
      split
      · exact ceilingQuotient_mono (cap_bounds _ _).2
      · omega
  · rename_i e
    have hx : allowed (2^k*z-1)=false := by
      cases hh : allowed (2^k*z-1) with
      | false => rfl
      | true =>
        have hm := allowed_mod_three hh
        rw [shift_mod z k hz,hr] at hm
        exact (e hm).elim
    simp [hx]

theorem triple_from_large {z : ℕ} (hzlo : 5777 ≤ z) (hzhi : z ≤ 2000000)
    (hw : scale < primeWeight z) :
    z%3=1 ∧ allowed (2*z-1)=true ∧ allowed (4*z-3)=true := by
  have hz : 0 < z := by omega
  have hbase : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ scale := by
    split
    · exact ceilingQuotient_le (by decide) (cap_bounds _ _).2
    · omega
  have hrem : z%3=1 := by
    have hr := Nat.mod_lt z (by decide : 0 < 3)
    by_contra hh
    rcases (show z%3=0 ∨ z%3=2 by omega) with h | h
    · exact (Nat.not_le.mpr hw) ((weight_template hz h hbase).trans (by decide))
    · exact (Nat.not_le.mpr hw) ((weight_template hz h hbase).trans (by decide))
  have hfirst : allowed (2*z-1)=true := by
    cases h : allowed (2*z-1) with
    | true => rfl
    | false =>
      have h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ 0 := by simp [h]
      exact ((Nat.not_le.mpr hw) ((weight_template hz hrem h1).trans (by decide))).elim
  refine ⟨hrem,hfirst,?_⟩
  cases hd : allowed (4*z-3) with
  | true => rfl
  | false =>
    let p:=2*z-1
    have hp : p≤2^54 := by dsimp [p]; omega
    have he : 2*p-1 = 4*z-3 := by dsimp [p]; omega
    have hforbid : allowed (4*p-1)=false := by
      cases h : allowed (4*p-1) with
      | false => rfl
      | true =>
        have hbad := allowed_mod_three h
        dsimp [p] at hbad
        omega
    have hb := cap_no_double (d:=4) hp (he ▸ hd) hforbid
    have h1 : (if allowed (2*z-1) then ceilingQuotient (cap 5 (2*z-1)) 2 else 0) ≤ 5*scale/8 := by
      rw [if_pos hfirst]
      exact ceilingQuotient_le (by decide) (hb.trans (by decide))
    exact ((Nat.not_le.mpr hw) ((weight_template hz hrem h1).trans (by decide))).elim

end E1052Avoid27361Fiber

-- Component: lean/NonMersenne.lean
namespace E1052Avoid27361NonMersenne

open scoped BigOperators
open E1052ThickPaths E1052Avoid27361Fiber

def oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)

def exponent (q : ℕ) : ℕ := (q+1).factorization 2

def coefficient (q : ℕ) : ℚ :=
  if (oddPart q).Prime ∧ oddPart q ≤ 2000000 then (cap 5 q : ℚ)/scale else 2

def increment (q : ℕ) : ℚ := coefficient q/((q:ℚ)-1)

def weight (z : ℕ) : ℚ := if z ≤ 2000000 then (primeWeight z:ℚ)/scale else 4/3

private theorem coefficient_nonneg (q : ℕ) : 0 ≤ coefficient q := by
  unfold coefficient
  split <;> positivity

theorem increment_nonneg {q : ℕ} (hq : 2 ≤ q) : 0 ≤ increment q := by
  have hq' : (2:ℚ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (coefficient_nonneg q) (by linarith)

private theorem allowed_large {P : Finset ℕ}
    (hnot : 27361 ∉ P)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    {q : ℕ} (hq : q ∈ P) (hlarge : 2000 < q) : allowed q = true := by
  have hn := E1052ThickSetup.consumed_unavailable hKnown hUnique hq (by omega)
  have hmod := E1052ThickSetup.simple_mod_three (fun q hq => (hP q hq).1)
    (hKnown (by decide : 3 ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ)))
    (hKnown (by decide : 5 ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ)))
    hUnique hq (by omega) (by omega)
  exact allowed_of_good (hP q hq).1 hlarge hmod
    (hn 5 (by decide)) (hn 7 (by decide)) (hn 31 (by decide)) (hn 223 (by decide)) (fun e => hnot (e ▸ hq))

private theorem terminal_data {P S : Finset ℕ} {q L : ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (hCover : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S)
    (hFloor : ∀ z ∈ S, L ≤ z)
    (hq : q ∈ P) (hT : Terminal P q) (hN : oddPart q ≠ 1) :
    (1 ≤ exponent q ∧ q+1=2^(exponent q)*oddPart q) ∧
      (1 < oddPart q ∧ (oddPart q).primeFactors ⊆ S) ∧ 2*L ≤ q+1 := by
  obtain ⟨hk,ho,he,hsub⟩ :=
    terminal_shift_canonical ((hP q hq).1.odd_of_ne_two (hP q hq).2) hT hCover
  change 1 ≤ exponent q at hk
  change Odd (oddPart q) at ho
  change q+1=2^(exponent q)*oddPart q at he
  change (oddPart q).primeFactors ⊆ S at hsub
  have hu0 := ho.pos
  have hu1 : 1 < oddPart q := by omega
  have hp := Nat.minFac_prime hN
  have hd := Nat.minFac_dvd (oddPart q)
  have huf := (hFloor _ (hsub (Nat.mem_primeFactors.mpr ⟨hp,hd,hu0.ne'⟩))).trans
    (Nat.le_of_dvd hu0 hd)
  refine ⟨⟨hk,he⟩,⟨hu1,hsub⟩,?_⟩
  rw [he]
  exact Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk) huf

private theorem path_edges {P S : Finset ℕ}
    (hnot : 27361 ∉ P)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ P ∨ r ∈ S)
    (hFloor : ∀ z ∈ S, 2048 ≤ z) {r : ℕ} {xs : List ℕ}
    (hr : 2048 ≤ r) (hC : List.IsChain (LeastChild P) (r::xs))
    (hmem : ∀ q ∈ r::xs, q ∈ P) : List.IsChain FiberEdge (r::xs) := by
  induction xs generalizing r with
  | nil => exact .singleton _
  | cons q ys ih =>
    obtain ⟨he,hT⟩ := List.isChain_cons_cons.mp hC
    have hrP := hmem r (by simp)
    have hqP := hmem q (by simp)
    have hg := child_growth hP hrP hqP he.1
    have ha := allowed_large hnot hP hKnown hUnique hqP (by omega)
    refine .cons_cons (edge_of_selected_info ha
      (selected_multiplier hP hFloor hrP hqP hr he (hCover q hqP))) ?_
    exact ih (by omega) hT (fun p hp => hmem p (List.mem_cons_of_mem _ hp))

theorem path_le {P S : Finset ℕ} {L : ℕ}
    (hnot : 27361 ∉ P)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ z : ℕ, z.Prime → z ≠ 2 → z ∣ q+1 → z ∈ P ∨ z ∈ S)
    (hL : 4700 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (r : ℕ) (hr : r ∈ P) (hT : Terminal P r) (hN : oddPart r ≠ 1)
    (xs : List ℕ) (hC : List.IsChain (LeastChild P) (r::xs))
    (hmem : ∀ q ∈ r::xs, q ∈ P) :
    pathAbundance r xs ≤ 1+increment r := by
  have hr2 := (hP r hr).1.two_le
  by_cases hfit : (oddPart r).Prime ∧ oddPart r ≤ 2000000
  · have hbig := (terminal_data hP (hCover r hr) hFloor hr hT hN).2.2
    have he := path_edges hnot hP hKnown hUnique hCover
      (fun z hz => (by omega : 2048 ≤ L).trans (hFloor z hz))
      (by omega : 2048 ≤ r) hC hmem
    simpa only [increment,coefficient,if_pos hfit] using cap_path 5 hr2 he
  · have hx : List.IsChain (fun p q : ℕ => 2*p≤q+1) (r::xs) :=
      hC.imp_of_mem_imp fun p q hp hq he => child_growth hP (hmem p hp) (hmem q hq) he.1
    simpa only [increment,coefficient,if_neg hfit] using geometry_cap hr2 hx

private theorem prime_increment_sum {S T : Finset ℕ} {L : ℕ}
    (hL : 2 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (hmap : ∀ q ∈ T, oddPart q ∈ S)
    (hrep : ∀ q ∈ T, 1 ≤ exponent q ∧ q+1=2^(exponent q)*oddPart q)
    (hpr : ∀ q ∈ T, (oddPart q).Prime)
    (hallow : ∀ q ∈ T, allowed q = true) :
    (∑ q ∈ T, increment q) ≤ ((L:ℚ)/((L:ℚ)-1))*∑ z ∈ S,weight z/(z:ℚ) := by
  refine E1052ThickFibers.sum_terminal_fibers_le (u := oddPart) (e := exponent)
    (a := coefficient) (C := weight) hL hFloor hmap hrep
    (fun q _ => coefficient_nonneg q) ?_
  intro z _
  let K := (T.filter fun q => oddPart q=z).image exponent
  have hK (k : ℕ) (hk : k ∈ K) :
      ∃ q ∈ T, k=exponent q ∧ oddPart q=z ∧ 1≤k ∧ 2^k*z-1=q := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hqT,hqz⟩ := Finset.mem_filter.mp hq
    refine ⟨q,hqT,rfl,hqz,(hrep q hqT).1,?_⟩
    have he := (hrep q hqT).2
    rw [hqz] at he
    omega
  change (∑ k ∈ K, coefficient (2^k*z-1)/2^k) ≤ weight z
  by_cases hsmall : z ≤ 2000000
  · rw [weight,if_pos hsmall]
    calc
      _ = ∑ k ∈ K, (cap 5 (2^k*z-1):ℚ)/scale/(2:ℚ)^k := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨q,hq,_,hqz,_,he⟩ := hK k hk
        have hfit : (oddPart q).Prime ∧ oddPart q ≤ 2000000 :=
          ⟨hpr q hq,by rw [hqz]; exact hsmall⟩
        rw [he,coefficient,if_pos hfit]
      _ ≤ _ := coefficient_sum fun k hk => by
        obtain ⟨q,hq,_,_,hk1,he⟩ := hK k hk
        exact ⟨hk1,he.symm ▸ hallow q hq⟩
  · rw [weight,if_neg hsmall]
    calc
      _ = ∑ k ∈ K, (2:ℚ)/2^k := by
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨q,_,_,hqz,_,he⟩ := hK k hk
        rw [he,coefficient,if_neg (fun h => hsmall (by simpa only [hqz] using h.2))]
      _ ≤ _ := E1052ThickFibers.dyadic_fiber (u := z) fun k hk => by
        obtain ⟨q,hq,heq,hqz,hk1,_⟩ := hK k hk
        have hm := allowed_mod_three (hallow q hq)
        refine ⟨hk1,?_⟩
        rw [heq,← hqz,← (hrep q hq).2]
        omega

theorem terminal_sum_le {P S T : Finset ℕ} {L : ℕ} {B : ℚ}
    (hnot : 27361 ∉ P)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hKnown : ({3,5,7,19,31,223,991,1783} : Finset ℕ) ⊆ P)
    (hUnique : ∀ r ∈ P, ∀ p ∈ P, ∀ q ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (hCover : ∀ q ∈ P, ∀ z : ℕ, z.Prime → z ≠ 2 → z ∣ q+1 → z ∈ P ∨ z ∈ S)
    (hL : 4700 ≤ L) (hFloor : ∀ z ∈ S, L ≤ z)
    (hB : (∑ z ∈ S, 1/(z:ℚ)) ≤ B) (hB1 : B < 1)
    (hTP : T ⊆ P) (hT : ∀ q ∈ T, Terminal P q ∧ oddPart q ≠ 1) :
    (∑ q ∈ T, increment q) ≤ ((L:ℚ)/((L:ℚ)-1)) *
      ((∑ z ∈ S,weight z/(z:ℚ))+(4/3)*(B^2/(1-B))) := by
  classical
  have hinfo (q : ℕ) (hq : q ∈ T) :=
    terminal_data hP (hCover q (hTP hq)) hFloor (hTP hq) (hT q hq).1 (hT q hq).2
  have hallow (q : ℕ) (hq : q ∈ T) : allowed q = true := by
    have hg := (hinfo q hq).2.2
    exact allowed_large hnot hP hKnown hUnique (hTP hq) (by omega)
  let Tp := T.filter fun q => (oddPart q).Prime
  let Tc := T.filter fun q => ¬(oddPart q).Prime
  have hTp (q : ℕ) (hq : q ∈ Tp) : q ∈ T ∧ (oddPart q).Prime := Finset.mem_filter.mp hq
  have hTc (q : ℕ) (hq : q ∈ Tc) : q ∈ T ∧ ¬(oddPart q).Prime := Finset.mem_filter.mp hq
  have hL2 : 2 ≤ L := by omega
  have hp := prime_increment_sum (T := Tp) hL2 hFloor
    (fun q hq => (hinfo q (hTp q hq).1).2.1.2
      (Nat.mem_primeFactors.mpr ⟨(hTp q hq).2,dvd_refl _,(hTp q hq).2.ne_zero⟩))
    (fun q hq => (hinfo q (hTp q hq).1).1)
    (fun q hq => (hTp q hq).2) (fun q hq => hallow q (hTp q hq).1)
  have hc := E1052ThickFibers.sum_composite_terminal_increments (T := Tc)
    (u := oddPart) (e := exponent) hL2 hFloor hB hB1
    (fun q hq => (hinfo q (hTc q hq).1).1)
    (fun q hq => ⟨(hinfo q (hTc q hq).1).2.1.1,(hTc q hq).2,(hinfo q (hTc q hq).1).2.1.2⟩)
    (fun q hq => allowed_mod_three (hallow q (hTc q hq).1))
  have hcEq : (∑ q ∈ Tc, increment q) = ∑ q ∈ Tc,2/((q:ℚ)-1) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [increment,coefficient,if_neg (fun h => (hTc q hq).2 h.1)]
  calc
    _ = (∑ q ∈ Tp,increment q)+(∑ q ∈ Tc,increment q) :=
      (Finset.sum_filter_add_sum_filter_not T (fun q => (oddPart q).Prime) increment).symm
    _ ≤ ((L:ℚ)/((L:ℚ)-1))*(∑ z ∈ S,weight z/(z:ℚ)) +
        ((L:ℚ)/((L:ℚ)-1))*(4/3)*(B^2/(1-B)) :=
      add_le_add hp (hcEq.trans_le hc)
    _ = _ := by rw [mul_add,mul_assoc]

end E1052Avoid27361NonMersenne

-- Component: lean/GenericFinish.body
namespace E1052Avoid27361Finish

open scoped BigOperators
open E1052ThickPaths E1052ThickMersenne E1052ThickAggregation

/-- Finish the abundance contradiction from the physical branch data and
the certified terminal bounds, uniformly in the three budget cases. -/
theorem generic_finish {mode : Mode} {f : Flags} {P S : Finset ℕ}
    {m K K' : ℕ} {Q : ℚ}
    (B : BranchFacts mode f P S) (hnot : 27361 ∉ P) (hK : 0 < K)
    (hE : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * K * (∏ p ∈ P, p))
    (hm : 48 ≤ m)
    (hC : (K' : ℚ) / K ≤ 1/(1-budgetReciprocal mode/lower mode))
    (hRecip : (∑ z ∈ S, 1/(z:ℚ)) ≤ budgetReciprocal mode)
    (hQ : (∑ z ∈ S, E1052Avoid27361NonMersenne.weight z/(z:ℚ)) ≤ Q)
    (hSmall : terminalBound (lower mode) (budgetReciprocal mode) Q < threshold mode)
    (hCompatible : ¬ (f.at7927 = true ∧ f.at37657 = true))
    (tailBound : ∀ (n : ℕ) (T : Finset ℕ) (a : ℕ), T.card = n → 4 ≤ a →
      (∀ q ∈ T, a ≤ q) → (∀ q ∈ T, ∀ q' ∈ T, q < q' → 2*q+1 ≤ q') →
      ∏ q ∈ T, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-3)) :
    False := by
  let D := terminalBound (lower mode) (budgetReciprocal mode) Q
  have hD : D < threshold mode := hSmall
  have ht : threshold mode < 1 := by cases mode <;> norm_num [threshold]
  have hD1 : D < 1 := hD.trans ht
  have hL : 4700 ≤ lower mode := by cases mode <;> decide
  have hLq : (4700:ℚ) ≤ lower mode := by exact_mod_cast hL
  have hB1 : budgetReciprocal mode < 1 := by cases mode <;> norm_num [budgetReciprocal]
  have hC0 : (0:ℚ) ≤ 1/(1-budgetReciprocal mode/lower mode) := by
    cases mode <;> norm_num [budgetReciprocal,lower]
  have hKnown : ({3,5,7,19,31,223,991,1783}:Finset ℕ) ⊆ P := B.known_mem
  have hCover (q : ℕ) (hq : q ∈ P) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
      (hd : r ∣ q+1) : r ∈ P ∨ r ∈ S :=
    (B.cover q hq r hr hd).resolve_left hr2
  have hSum (T : Finset ℕ) (hTP : T ⊆ P)
      (hT : ∀ q ∈ T, Terminal P q ∧ ordCompl[2] (q+1) ≠ 1) :
      (∑ q ∈ T, E1052Avoid27361NonMersenne.increment q) ≤ D := by
    apply (E1052Avoid27361NonMersenne.terminal_sum_le hnot B.prime hKnown B.unique hCover hL
      B.lower_le hRecip hB1 hTP hT).trans
    dsimp [D,terminalBound]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hQ _)
      (div_nonneg (by positivity) (by linarith))
  have hForest := forest_majorant B.prime B.unique (fun r => ordCompl[2] (r+1)=1)
    (terminalWeight mode f) E1052Avoid27361NonMersenne.increment (mersenneWeight mode f) D
    (mersenne_path_le B) (E1052Avoid27361NonMersenne.path_le hnot B.prime hKnown B.unique hCover hL B.lower_le)
    (fun r hr _ _ => E1052Avoid27361NonMersenne.increment_nonneg (B.prime r hr).1.two_le)
    (mersenne_product_le B tailBound) hSum hD1
  have hScaled : 2*(1-D) ≤ E1052ThickMersenne.weight mode f :=
    E1052ThickBalance.scaled_leaf_bound (fun p hp => (B.prime p hp).1.pos)
      hK hE hm hC hC0 hForest hD1 (le_refl _)
  exact abundance_contradiction (A := 2) (le_refl _) hScaled
    (weights_certified mode f hCompatible) hD ht

end E1052Avoid27361Finish


#print axioms E1052Avoid27361Finish.generic_finish
