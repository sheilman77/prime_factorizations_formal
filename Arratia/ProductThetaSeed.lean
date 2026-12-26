module

public import Arratia.ProductThetaScan

@[expose] public section

/-! Certified lower sum of prime logarithms through 98304. -/

namespace Arratia.Product
open Arithmetic Real

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem below2 : Below 2 0 → Below 4096 4027194716923 :=
  check_sound 4094 2 0 (by decide) (by decide) (by decide +kernel)

theorem below4096 : Below 4096 4027194716923 → Below 8192 8063753335911 :=
  check_sound 4096 4096 4027194716923 (by decide) (by decide) (by decide +kernel)

theorem below8192 : Below 8192 8063753335911 → Below 12288 12131647143286 :=
  check_sound 4096 8192 8063753335911 (by decide) (by decide) (by decide +kernel)

theorem below12288 : Below 12288 12131647143286 → Below 16384 16254372007225 :=
  check_sound 4096 12288 12131647143286 (by decide) (by decide) (by decide +kernel)

theorem below16384 : Below 16384 16254372007225 → Below 20480 20300355521769 :=
  check_sound 4096 16384 16254372007225 (by decide) (by decide) (by decide +kernel)

theorem below20480 : Below 20480 20300355521769 → Below 24576 24439109861779 :=
  check_sound 4096 20480 20300355521769 (by decide) (by decide) (by decide +kernel)

theorem below24576 : Below 24576 24439109861779 → Below 28672 28504881172050 :=
  check_sound 4096 24576 24439109861779 (by decide) (by decide) (by decide +kernel)

theorem below28672 : Below 28672 28504881172050 → Below 32768 32513506438948 :=
  check_sound 4096 28672 28504881172050 (by decide) (by decide) (by decide +kernel)

theorem below32768 : Below 32768 32513506438948 → Below 36864 36654245830480 :=
  check_sound 4096 32768 32513506438948 (by decide) (by decide) (by decide +kernel)

theorem below36864 : Below 36864 36654245830480 → Below 40960 40670135064402 :=
  check_sound 4096 36864 36654245830480 (by decide) (by decide) (by decide +kernel)

theorem below40960 : Below 40960 40670135064402 → Below 45056 44830549891080 :=
  check_sound 4096 40960 40670135064402 (by decide) (by decide) (by decide +kernel)

theorem below45056 : Below 45056 44830549891080 → Below 49152 48844138425558 :=
  check_sound 4096 45056 44830549891080 (by decide) (by decide) (by decide +kernel)

theorem below49152 : Below 49152 48844138425558 → Below 53248 52975251678922 :=
  check_sound 4096 49152 48844138425558 (by decide) (by decide) (by decide +kernel)

theorem below53248 : Below 53248 52975251678922 → Below 57344 57146935038698 :=
  check_sound 4096 53248 52975251678922 (by decide) (by decide) (by decide +kernel)

theorem below57344 : Below 57344 57146935038698 → Below 61440 61158302047389 :=
  check_sound 4096 57344 57146935038698 (by decide) (by decide) (by decide +kernel)

theorem below61440 : Below 61440 61158302047389 → Below 65536 65171804841503 :=
  check_sound 4096 61440 61158302047389 (by decide) (by decide) (by decide +kernel)

theorem below65536 : Below 65536 65171804841503 → Below 69632 69219498981661 :=
  check_sound 4096 65536 65171804841503 (by decide) (by decide) (by decide +kernel)

theorem below69632 : Below 69632 69219498981661 → Below 73728 73411906190075 :=
  check_sound 4096 69632 69219498981661 (by decide) (by decide) (by decide +kernel)

theorem below73728 : Below 73728 73411906190075 → Below 77824 77546734592257 :=
  check_sound 4096 73728 73411906190075 (by decide) (by decide) (by decide +kernel)

theorem below77824 : Below 77824 77546734592257 → Below 81920 81610643698578 :=
  check_sound 4096 77824 77546734592257 (by decide) (by decide) (by decide +kernel)

theorem below81920 : Below 81920 81610643698578 → Below 86016 85624144133701 :=
  check_sound 4096 81920 81610643698578 (by decide) (by decide) (by decide +kernel)

theorem below86016 : Below 86016 85624144133701 → Below 90112 89768638054500 :=
  check_sound 4096 86016 85624144133701 (by decide) (by decide) (by decide +kernel)

theorem below90112 : Below 90112 89768638054500 → Below 94208 93883901967097 :=
  check_sound 4096 90112 89768638054500 (by decide) (by decide) (by decide +kernel)

theorem below94208 : Below 94208 93883901967097 → Below 98305 97922706826175 :=
  check_sound 4097 94208 93883901967097 (by decide) (by decide) (by decide +kernel)

theorem initial_theta : (97922:ℝ) ≤ theta 98304 := by
  have h2 : Below 2 0 := by simp [Below,thetaBelow,show primesBelow 2 = ∅ by decide]
  have h4096 := below2 h2
  have h8192 := below4096 h4096
  have h12288 := below8192 h8192
  have h16384 := below12288 h12288
  have h20480 := below16384 h16384
  have h24576 := below20480 h20480
  have h28672 := below24576 h24576
  have h32768 := below28672 h28672
  have h36864 := below32768 h32768
  have h40960 := below36864 h36864
  have h45056 := below40960 h40960
  have h49152 := below45056 h45056
  have h53248 := below49152 h49152
  have h57344 := below53248 h53248
  have h61440 := below57344 h57344
  have h65536 := below61440 h61440
  have h69632 := below65536 h65536
  have h73728 := below69632 h69632
  have h77824 := below73728 h73728
  have h81920 := below77824 h77824
  have h86016 := below81920 h81920
  have h90112 := below86016 h86016
  have h94208 := below90112 h90112
  have h98305 := below94208 h94208
  have ht := Grid.theta_succ 98304
  norm_num [Below,scale] at h98305 ht
  linarith only [h98305,ht]

end Arratia.Product
