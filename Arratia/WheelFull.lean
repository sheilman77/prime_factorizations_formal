module

public import Arratia.WheelTest
public import Arratia.WheelProof

@[expose] public section

namespace Arratia.Wheel

theorem full : Checked 0 510510 0 92160 :=
  (combine
   (combine
   (combine
   (combine
   (combine
   (combine
   (correct batch0)
   (combine
   (correct batch4096)
   (correct batch8192)))
   (combine
   (combine
   (correct batch12288)
   (correct batch16384))
   (combine
   (correct batch20480)
   (correct batch24576))))
   (combine
   (combine
   (combine
   (correct batch28672)
   (correct batch32768))
   (combine
   (correct batch36864)
   (correct batch40960)))
   (combine
   (combine
   (correct batch45056)
   (correct batch49152))
   (combine
   (correct batch53248)
   (correct batch57344)))))
   (combine
   (combine
   (combine
   (combine
   (correct batch61440)
   (correct batch65536))
   (combine
   (correct batch69632)
   (correct batch73728)))
   (combine
   (combine
   (correct batch77824)
   (correct batch81920))
   (combine
   (correct batch86016)
   (correct batch90112))))
   (combine
   (combine
   (combine
   (correct batch94208)
   (correct batch98304))
   (combine
   (correct batch102400)
   (correct batch106496)))
   (combine
   (combine
   (correct batch110592)
   (correct batch114688))
   (combine
   (correct batch118784)
   (correct batch122880))))))
   (combine
   (combine
   (combine
   (combine
   (correct batch126976)
   (combine
   (correct batch131072)
   (correct batch135168)))
   (combine
   (combine
   (correct batch139264)
   (correct batch143360))
   (combine
   (correct batch147456)
   (correct batch151552))))
   (combine
   (combine
   (combine
   (correct batch155648)
   (correct batch159744))
   (combine
   (correct batch163840)
   (correct batch167936)))
   (combine
   (combine
   (correct batch172032)
   (correct batch176128))
   (combine
   (correct batch180224)
   (correct batch184320)))))
   (combine
   (combine
   (combine
   (combine
   (correct batch188416)
   (correct batch192512))
   (combine
   (correct batch196608)
   (correct batch200704)))
   (combine
   (combine
   (correct batch204800)
   (correct batch208896))
   (combine
   (correct batch212992)
   (correct batch217088))))
   (combine
   (combine
   (combine
   (correct batch221184)
   (correct batch225280))
   (combine
   (correct batch229376)
   (correct batch233472)))
   (combine
   (combine
   (correct batch237568)
   (correct batch241664))
   (combine
   (correct batch245760)
   (correct batch249856)))))))
   (combine
   (combine
   (combine
   (combine
   (combine
   (correct batch253952)
   (combine
   (correct batch258048)
   (correct batch262144)))
   (combine
   (combine
   (correct batch266240)
   (correct batch270336))
   (combine
   (correct batch274432)
   (correct batch278528))))
   (combine
   (combine
   (combine
   (correct batch282624)
   (correct batch286720))
   (combine
   (correct batch290816)
   (correct batch294912)))
   (combine
   (combine
   (correct batch299008)
   (correct batch303104))
   (combine
   (correct batch307200)
   (correct batch311296)))))
   (combine
   (combine
   (combine
   (combine
   (correct batch315392)
   (correct batch319488))
   (combine
   (correct batch323584)
   (correct batch327680)))
   (combine
   (combine
   (correct batch331776)
   (correct batch335872))
   (combine
   (correct batch339968)
   (correct batch344064))))
   (combine
   (combine
   (combine
   (correct batch348160)
   (correct batch352256))
   (combine
   (correct batch356352)
   (correct batch360448)))
   (combine
   (combine
   (correct batch364544)
   (correct batch368640))
   (combine
   (correct batch372736)
   (correct batch376832))))))
   (combine
   (combine
   (combine
   (combine
   (combine
   (correct batch380928)
   (correct batch385024))
   (combine
   (correct batch389120)
   (correct batch393216)))
   (combine
   (combine
   (correct batch397312)
   (correct batch401408))
   (combine
   (correct batch405504)
   (correct batch409600))))
   (combine
   (combine
   (combine
   (correct batch413696)
   (correct batch417792))
   (combine
   (correct batch421888)
   (correct batch425984)))
   (combine
   (combine
   (correct batch430080)
   (correct batch434176))
   (combine
   (correct batch438272)
   (correct batch442368)))))
   (combine
   (combine
   (combine
   (combine
   (correct batch446464)
   (correct batch450560))
   (combine
   (correct batch454656)
   (correct batch458752)))
   (combine
   (combine
   (correct batch462848)
   (correct batch466944))
   (combine
   (correct batch471040)
   (correct batch475136))))
   (combine
   (combine
   (combine
   (correct batch479232)
   (correct batch483328))
   (combine
   (correct batch487424)
   (correct batch491520)))
   (combine
   (combine
   (correct batch495616)
   (correct batch499712))
   (combine
   (correct batch503808)
   (correct batch507904))))))))

theorem all_real (y : ℝ) (hy : 0 ≤ y) : |SmallTail.error 19 y| ≤ 6 :=
  seed full y hy

end Arratia.Wheel
