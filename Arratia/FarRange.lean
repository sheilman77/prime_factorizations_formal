module

public import Arratia.StripesProof
public import Arratia.FarTests

@[expose] public section

namespace Arratia.Stripes.Far

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem segment : Segment width 16777217 33554433 c512 c1024 :=
  (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (checked (r:=16908289) (d:=c516) tested512 rfl rfl)
    (checked (r:=17039361) (d:=c520) tested516 rfl rfl))
    (combine
    (checked (r:=17170433) (d:=c524) tested520 rfl rfl)
    (checked (r:=17301505) (d:=c528) tested524 rfl rfl)))
    (combine
    (combine
    (checked (r:=17432577) (d:=c532) tested528 rfl rfl)
    (checked (r:=17563649) (d:=c536) tested532 rfl rfl))
    (combine
    (checked (r:=17694721) (d:=c540) tested536 rfl rfl)
    (checked (r:=17825793) (d:=c544) tested540 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=17956865) (d:=c548) tested544 rfl rfl)
    (checked (r:=18087937) (d:=c552) tested548 rfl rfl))
    (combine
    (checked (r:=18219009) (d:=c556) tested552 rfl rfl)
    (checked (r:=18350081) (d:=c560) tested556 rfl rfl)))
    (combine
    (combine
    (checked (r:=18481153) (d:=c564) tested560 rfl rfl)
    (checked (r:=18612225) (d:=c568) tested564 rfl rfl))
    (combine
    (checked (r:=18743297) (d:=c572) tested568 rfl rfl)
    (checked (r:=18874369) (d:=c576) tested572 rfl rfl)))))
    (combine
    (combine
    (combine
    (combine
    (checked (r:=19005441) (d:=c580) tested576 rfl rfl)
    (checked (r:=19136513) (d:=c584) tested580 rfl rfl))
    (combine
    (checked (r:=19267585) (d:=c588) tested584 rfl rfl)
    (checked (r:=19398657) (d:=c592) tested588 rfl rfl)))
    (combine
    (combine
    (checked (r:=19529729) (d:=c596) tested592 rfl rfl)
    (checked (r:=19660801) (d:=c600) tested596 rfl rfl))
    (combine
    (checked (r:=19791873) (d:=c604) tested600 rfl rfl)
    (checked (r:=19922945) (d:=c608) tested604 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=20054017) (d:=c612) tested608 rfl rfl)
    (checked (r:=20185089) (d:=c616) tested612 rfl rfl))
    (combine
    (checked (r:=20316161) (d:=c620) tested616 rfl rfl)
    (checked (r:=20447233) (d:=c624) tested620 rfl rfl)))
    (combine
    (combine
    (checked (r:=20578305) (d:=c628) tested624 rfl rfl)
    (checked (r:=20709377) (d:=c632) tested628 rfl rfl))
    (combine
    (checked (r:=20840449) (d:=c636) tested632 rfl rfl)
    (checked (r:=20971521) (d:=c640) tested636 rfl rfl))))))
    (combine
    (combine
    (combine
    (combine
    (combine
    (checked (r:=21102593) (d:=c644) tested640 rfl rfl)
    (checked (r:=21233665) (d:=c648) tested644 rfl rfl))
    (combine
    (checked (r:=21364737) (d:=c652) tested648 rfl rfl)
    (checked (r:=21495809) (d:=c656) tested652 rfl rfl)))
    (combine
    (combine
    (checked (r:=21626881) (d:=c660) tested656 rfl rfl)
    (checked (r:=21757953) (d:=c664) tested660 rfl rfl))
    (combine
    (checked (r:=21889025) (d:=c668) tested664 rfl rfl)
    (checked (r:=22020097) (d:=c672) tested668 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=22151169) (d:=c676) tested672 rfl rfl)
    (checked (r:=22282241) (d:=c680) tested676 rfl rfl))
    (combine
    (checked (r:=22413313) (d:=c684) tested680 rfl rfl)
    (checked (r:=22544385) (d:=c688) tested684 rfl rfl)))
    (combine
    (combine
    (checked (r:=22675457) (d:=c692) tested688 rfl rfl)
    (checked (r:=22806529) (d:=c696) tested692 rfl rfl))
    (combine
    (checked (r:=22937601) (d:=c700) tested696 rfl rfl)
    (checked (r:=23068673) (d:=c704) tested700 rfl rfl)))))
    (combine
    (combine
    (combine
    (combine
    (checked (r:=23199745) (d:=c708) tested704 rfl rfl)
    (checked (r:=23330817) (d:=c712) tested708 rfl rfl))
    (combine
    (checked (r:=23461889) (d:=c716) tested712 rfl rfl)
    (checked (r:=23592961) (d:=c720) tested716 rfl rfl)))
    (combine
    (combine
    (checked (r:=23724033) (d:=c724) tested720 rfl rfl)
    (checked (r:=23855105) (d:=c728) tested724 rfl rfl))
    (combine
    (checked (r:=23986177) (d:=c732) tested728 rfl rfl)
    (checked (r:=24117249) (d:=c736) tested732 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=24248321) (d:=c740) tested736 rfl rfl)
    (checked (r:=24379393) (d:=c744) tested740 rfl rfl))
    (combine
    (checked (r:=24510465) (d:=c748) tested744 rfl rfl)
    (checked (r:=24641537) (d:=c752) tested748 rfl rfl)))
    (combine
    (combine
    (checked (r:=24772609) (d:=c756) tested752 rfl rfl)
    (checked (r:=24903681) (d:=c760) tested756 rfl rfl))
    (combine
    (checked (r:=25034753) (d:=c764) tested760 rfl rfl)
    (checked (r:=25165825) (d:=c768) tested764 rfl rfl)))))))
    (combine
    (combine
    (combine
    (combine
    (combine
    (combine
    (checked (r:=25296897) (d:=c772) tested768 rfl rfl)
    (checked (r:=25427969) (d:=c776) tested772 rfl rfl))
    (combine
    (checked (r:=25559041) (d:=c780) tested776 rfl rfl)
    (checked (r:=25690113) (d:=c784) tested780 rfl rfl)))
    (combine
    (combine
    (checked (r:=25821185) (d:=c788) tested784 rfl rfl)
    (checked (r:=25952257) (d:=c792) tested788 rfl rfl))
    (combine
    (checked (r:=26083329) (d:=c796) tested792 rfl rfl)
    (checked (r:=26214401) (d:=c800) tested796 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=26345473) (d:=c804) tested800 rfl rfl)
    (checked (r:=26476545) (d:=c808) tested804 rfl rfl))
    (combine
    (checked (r:=26607617) (d:=c812) tested808 rfl rfl)
    (checked (r:=26738689) (d:=c816) tested812 rfl rfl)))
    (combine
    (combine
    (checked (r:=26869761) (d:=c820) tested816 rfl rfl)
    (checked (r:=27000833) (d:=c824) tested820 rfl rfl))
    (combine
    (checked (r:=27131905) (d:=c828) tested824 rfl rfl)
    (checked (r:=27262977) (d:=c832) tested828 rfl rfl)))))
    (combine
    (combine
    (combine
    (combine
    (checked (r:=27394049) (d:=c836) tested832 rfl rfl)
    (checked (r:=27525121) (d:=c840) tested836 rfl rfl))
    (combine
    (checked (r:=27656193) (d:=c844) tested840 rfl rfl)
    (checked (r:=27787265) (d:=c848) tested844 rfl rfl)))
    (combine
    (combine
    (checked (r:=27918337) (d:=c852) tested848 rfl rfl)
    (checked (r:=28049409) (d:=c856) tested852 rfl rfl))
    (combine
    (checked (r:=28180481) (d:=c860) tested856 rfl rfl)
    (checked (r:=28311553) (d:=c864) tested860 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=28442625) (d:=c868) tested864 rfl rfl)
    (checked (r:=28573697) (d:=c872) tested868 rfl rfl))
    (combine
    (checked (r:=28704769) (d:=c876) tested872 rfl rfl)
    (checked (r:=28835841) (d:=c880) tested876 rfl rfl)))
    (combine
    (combine
    (checked (r:=28966913) (d:=c884) tested880 rfl rfl)
    (checked (r:=29097985) (d:=c888) tested884 rfl rfl))
    (combine
    (checked (r:=29229057) (d:=c892) tested888 rfl rfl)
    (checked (r:=29360129) (d:=c896) tested892 rfl rfl))))))
    (combine
    (combine
    (combine
    (combine
    (combine
    (checked (r:=29491201) (d:=c900) tested896 rfl rfl)
    (checked (r:=29622273) (d:=c904) tested900 rfl rfl))
    (combine
    (checked (r:=29753345) (d:=c908) tested904 rfl rfl)
    (checked (r:=29884417) (d:=c912) tested908 rfl rfl)))
    (combine
    (combine
    (checked (r:=30015489) (d:=c916) tested912 rfl rfl)
    (checked (r:=30146561) (d:=c920) tested916 rfl rfl))
    (combine
    (checked (r:=30277633) (d:=c924) tested920 rfl rfl)
    (checked (r:=30408705) (d:=c928) tested924 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=30539777) (d:=c932) tested928 rfl rfl)
    (checked (r:=30670849) (d:=c936) tested932 rfl rfl))
    (combine
    (checked (r:=30801921) (d:=c940) tested936 rfl rfl)
    (checked (r:=30932993) (d:=c944) tested940 rfl rfl)))
    (combine
    (combine
    (checked (r:=31064065) (d:=c948) tested944 rfl rfl)
    (checked (r:=31195137) (d:=c952) tested948 rfl rfl))
    (combine
    (checked (r:=31326209) (d:=c956) tested952 rfl rfl)
    (checked (r:=31457281) (d:=c960) tested956 rfl rfl)))))
    (combine
    (combine
    (combine
    (combine
    (checked (r:=31588353) (d:=c964) tested960 rfl rfl)
    (checked (r:=31719425) (d:=c968) tested964 rfl rfl))
    (combine
    (checked (r:=31850497) (d:=c972) tested968 rfl rfl)
    (checked (r:=31981569) (d:=c976) tested972 rfl rfl)))
    (combine
    (combine
    (checked (r:=32112641) (d:=c980) tested976 rfl rfl)
    (checked (r:=32243713) (d:=c984) tested980 rfl rfl))
    (combine
    (checked (r:=32374785) (d:=c988) tested984 rfl rfl)
    (checked (r:=32505857) (d:=c992) tested988 rfl rfl))))
    (combine
    (combine
    (combine
    (checked (r:=32636929) (d:=c996) tested992 rfl rfl)
    (checked (r:=32768001) (d:=c1000) tested996 rfl rfl))
    (combine
    (checked (r:=32899073) (d:=c1004) tested1000 rfl rfl)
    (checked (r:=33030145) (d:=c1008) tested1004 rfl rfl)))
    (combine
    (combine
    (checked (r:=33161217) (d:=c1012) tested1008 rfl rfl)
    (checked (r:=33292289) (d:=c1016) tested1012 rfl rfl))
    (combine
    (checked (r:=33423361) (d:=c1020) tested1016 rfl rfl)
    (checked (r:=33554433) (d:=c1024) tested1020 rfl rfl))))))))

end Arratia.Stripes.Far
