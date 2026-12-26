module

public import Arratia.StripesProof
public import Arratia.AboveTests

@[expose] public section

namespace Arratia.Stripes.Above

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem segment : Segment width 8388609 16777217 c256 c512 :=
  (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (checked (r:=8519681) (d:=c260) tested256 rfl rfl)
    (checked (r:=8650753) (d:=c264) tested260 rfl rfl))
    (combine
    (checked (r:=8781825) (d:=c268) tested264 rfl rfl)
    (checked (r:=8912897) (d:=c272) tested268 rfl rfl)))
    (combine
    (combine
    (checked (r:=9043969) (d:=c276) tested272 rfl rfl)
    (checked (r:=9175041) (d:=c280) tested276 rfl rfl))
    (combine
    (checked (r:=9306113) (d:=c284) tested280 rfl rfl)
    (checked (r:=9437185) (d:=c288) tested284 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=9568257) (d:=c292) tested288 rfl rfl)
    (checked (r:=9699329) (d:=c296) tested292 rfl rfl))
    (combine
    (checked (r:=9830401) (d:=c300) tested296 rfl rfl)
    (checked (r:=9961473) (d:=c304) tested300 rfl rfl)))
    (combine
    (combine
    (checked (r:=10092545) (d:=c308) tested304 rfl rfl)
    (checked (r:=10223617) (d:=c312) tested308 rfl rfl))
    (combine
    (checked (r:=10354689) (d:=c316) tested312 rfl rfl)
    (checked (r:=10485761) (d:=c320) tested316 rfl rfl)))))
    (combine
    (combine
    (combine
    (combine
    (checked (r:=10616833) (d:=c324) tested320 rfl rfl)
    (checked (r:=10747905) (d:=c328) tested324 rfl rfl))
    (combine
    (checked (r:=10878977) (d:=c332) tested328 rfl rfl)
    (checked (r:=11010049) (d:=c336) tested332 rfl rfl)))
    (combine
    (combine
    (checked (r:=11141121) (d:=c340) tested336 rfl rfl)
    (checked (r:=11272193) (d:=c344) tested340 rfl rfl))
    (combine
    (checked (r:=11403265) (d:=c348) tested344 rfl rfl)
    (checked (r:=11534337) (d:=c352) tested348 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=11665409) (d:=c356) tested352 rfl rfl)
    (checked (r:=11796481) (d:=c360) tested356 rfl rfl))
    (combine
    (checked (r:=11927553) (d:=c364) tested360 rfl rfl)
    (checked (r:=12058625) (d:=c368) tested364 rfl rfl)))
    (combine
    (combine
    (checked (r:=12189697) (d:=c372) tested368 rfl rfl)
    (checked (r:=12320769) (d:=c376) tested372 rfl rfl))
    (combine
    (checked (r:=12451841) (d:=c380) tested376 rfl rfl)
    (checked (r:=12582913) (d:=c384) tested380 rfl rfl))))))
    (combine
    (combine
    (combine
    (combine
    (combine
    (checked (r:=12713985) (d:=c388) tested384 rfl rfl)
    (checked (r:=12845057) (d:=c392) tested388 rfl rfl))
    (combine
    (checked (r:=12976129) (d:=c396) tested392 rfl rfl)
    (checked (r:=13107201) (d:=c400) tested396 rfl rfl)))
    (combine
    (combine
    (checked (r:=13238273) (d:=c404) tested400 rfl rfl)
    (checked (r:=13369345) (d:=c408) tested404 rfl rfl))
    (combine
    (checked (r:=13500417) (d:=c412) tested408 rfl rfl)
    (checked (r:=13631489) (d:=c416) tested412 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=13762561) (d:=c420) tested416 rfl rfl)
    (checked (r:=13893633) (d:=c424) tested420 rfl rfl))
    (combine
    (checked (r:=14024705) (d:=c428) tested424 rfl rfl)
    (checked (r:=14155777) (d:=c432) tested428 rfl rfl)))
    (combine
    (combine
    (checked (r:=14286849) (d:=c436) tested432 rfl rfl)
    (checked (r:=14417921) (d:=c440) tested436 rfl rfl))
    (combine
    (checked (r:=14548993) (d:=c444) tested440 rfl rfl)
    (checked (r:=14680065) (d:=c448) tested444 rfl rfl)))))
    (combine
    (combine
    (combine
    (combine
    (checked (r:=14811137) (d:=c452) tested448 rfl rfl)
    (checked (r:=14942209) (d:=c456) tested452 rfl rfl))
    (combine
    (checked (r:=15073281) (d:=c460) tested456 rfl rfl)
    (checked (r:=15204353) (d:=c464) tested460 rfl rfl)))
    (combine
    (combine
    (checked (r:=15335425) (d:=c468) tested464 rfl rfl)
    (checked (r:=15466497) (d:=c472) tested468 rfl rfl))
    (combine
    (checked (r:=15597569) (d:=c476) tested472 rfl rfl)
    (checked (r:=15728641) (d:=c480) tested476 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=15859713) (d:=c484) tested480 rfl rfl)
    (checked (r:=15990785) (d:=c488) tested484 rfl rfl))
    (combine
    (checked (r:=16121857) (d:=c492) tested488 rfl rfl)
    (checked (r:=16252929) (d:=c496) tested492 rfl rfl)))
    (combine
    (combine
    (checked (r:=16384001) (d:=c500) tested496 rfl rfl)
    (checked (r:=16515073) (d:=c504) tested500 rfl rfl))
    (combine
    (checked (r:=16646145) (d:=c508) tested504 rfl rfl)
    (checked (r:=16777217) (d:=c512) tested508 rfl rfl)))))))

end Arratia.Stripes.Above
