module

public import Arratia.GridSegment1
public import Arratia.GridSegment2
public import Arratia.GridSegment3
public import Arratia.GridSegment4

@[expose] public section

namespace Arratia.Grid

theorem complete : Span 2 216001 D 0 45702589543 13797052022420 :=
  (join (join (join (join (join row2 (join row4002 row8002)) (join row12002 (join row16002 row20002))) (join (join row24002 (join row28002 row32002)) (join (join row36002 row40002) (join row44002 row48002)))) (join (join (join row52002 (join row56002 row60002)) (join (join row64002 row68002) (join row72002 row76002))) (join (join row80002 (join row84002 row88002)) (join (join row92002 row96002) (join row100002 row104002))))) (join (join (join (join row108002 (join row112002 row116002)) (join row120002 (join row124002 row128002))) (join (join row132002 (join row136002 row140002)) (join (join row144002 row148002) (join row152002 row156002)))) (join (join (join row160002 (join row164002 row168002)) (join (join row172002 row176002) (join row180002 row184002))) (join (join row188002 (join row192002 row196002)) (join (join row200002 row204002) (join row208002 row212002))))))

end Arratia.Grid
